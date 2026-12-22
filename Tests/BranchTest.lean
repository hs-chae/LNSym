/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Arm.Exec
import Arm.Cfg.Cfg

/-!
Unit tests for the PC-relative immediate branches (B, BL, B.cond, CBZ/CBNZ).

The architecture computes the offset as `SignExtend(imm:'00', 64)`, i.e. the
two zero bits are appended *before* sign extension; these tests cover offsets
outside the window where shifting at the immediate's own width happens to
agree (|offset| ≥ 32 MiB for B/BL, ≥ 256 KiB for B.cond/CBZ/CBNZ), plus small
and negative offsets. See https://github.com/leanprover/LNSym/issues/250.
-/

section BranchTest

open BitVec

/-- PC after executing the single instruction `word` at PC 0 in the default
state (all registers and flags zero). -/
private def pcAfter (word : BitVec 32) : BitVec 64 :=
  read_pc (run 1 (set_program ArmState.default [(0#64, word)]))

-- B (imm26)
example : pcAfter 0x15000000#32 = 0x4000000#64 := by native_decide            -- b .+64MiB
example : pcAfter 0x14800000#32 = 0x2000000#64 := by native_decide            -- b .+32MiB
example : pcAfter 0x17000000#32 = 0xfffffffffc000000#64 := by native_decide   -- b .-64MiB
example : pcAfter 0x14000001#32 = 0x4#64 := by native_decide                  -- b .+4
example : pcAfter 0x17ffffff#32 = 0xfffffffffffffffc#64 := by native_decide   -- b .-4
-- BL (imm26): same target, and x30 gets the return address
example : pcAfter 0x95000000#32 = 0x4000000#64 := by native_decide            -- bl .+64MiB
example : read_gpr 64 30#5
    (run 1 (set_program ArmState.default [(0#64, 0x95000000#32)])) = 0x4#64 := by
  native_decide
-- B.cond (imm19); AL is always taken
example : pcAfter 0x5440000e#32 = 0x80000#64 := by native_decide              -- b.al .+512KiB
example : pcAfter 0x54c0000e#32 = 0xfffffffffff80000#64 := by native_decide   -- b.al .-512KiB
example : pcAfter 0x54ffffee#32 = 0xfffffffffffffffc#64 := by native_decide   -- b.al .-4
-- CBZ / CBNZ (imm19); x0 = 0 in the default state
example : pcAfter 0xb4400000#32 = 0x80000#64 := by native_decide              -- cbz x0, .+512KiB
example : pcAfter 0xb4c00000#32 = 0xfffffffffff80000#64 := by native_decide   -- cbz x0, .-512KiB
example : pcAfter 0xb5400000#32 = 0x4#64 := by native_decide                  -- cbnz x0 (not taken)

-- Cfg.create scans a prefix up to the first RET; a referenced destination
-- need not have a row. This documents that limitation, not a reachability fix.
private def prefixProgram : Program :=
  [(0#64, 0xb4000040#32),  -- cbz x0, .+8
   (4#64, 0xd65f03c0#32),  -- ret x30
   (8#64, 0x91000421#32),  -- add x1, x1, #1
   (12#64, 0xd65f03c0#32)] -- ret x30

private def prefixInitial (x0 : BitVec 64) : ArmState :=
  set_program (w (.GPR 30#5) 16#64 (w (.GPR 0#5) x0 ArmState.default)) prefixProgram

example : (List.range 4).map (fun n => (read_pc (run n (prefixInitial 0#64))).toNat) =
    [0, 8, 12, 16] := by native_decide
example : (List.range 3).map (fun n => (read_pc (run n (prefixInitial 1#64))).toNat) =
    [0, 4, 16] := by native_decide
example : read_gpr 64 1#5 (run 3 (prefixInitial 0#64)) = 1#64 := by native_decide
example : read_gpr 64 1#5 (run 2 (prefixInitial 1#64)) = 0#64 := by native_decide

example : (Cfg.create prefixProgram).toOption.map (fun cfg =>
    cfg.graph.map (fun (src, dst) =>
      (src.pc.toNat, dst.map (fun (x : Cfg.InstType) => x.pc.toNat)))) =
    some #[(0, [4, 8]), (4, [4])] := by native_decide
example : (Cfg.create prefixProgram).toOption.map (fun cfg => cfg.maybe_modified_regs) =
    some #[] := by native_decide

-- An explicit later range is scanned independently and sees the ADD effect.
example : (Cfg.create' 8#64 12#64 prefixProgram).toOption.map (fun cfg =>
    cfg.graph.map (fun (src, _) => src.pc.toNat)) = some #[8, 12] := by native_decide
example : (Cfg.create' 8#64 12#64 prefixProgram).toOption.map (fun cfg =>
    cfg.maybe_modified_regs) = some #[.GPR 1#5] := by native_decide

end BranchTest
