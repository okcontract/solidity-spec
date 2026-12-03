/-
// Copyright (C) 2026 OKcontract Pte. Ltd.
// SPDX-License-Identifier: GPL-3.0
-/
import Contract.Evm.PureFork
namespace Solidity.Conformance.ForkFrameTests
open Contract.Evm Contract.Evm.PureFork
/-- Bit n is set exactly when the pinned execution-specs table assigns byte n. -/
private def opcodeMask (f : Fork) := (List.range 256).foldl (fun acc n =>
  if f.assigned n.toUInt8 then acc + 2^n else acc) 0
-- shanghai instructions blob 3663b295cae32a1d79b5ecd612289d2c9a3c3116
example : opcodeMask .shanghai = 0xa43f0000000000000000001fffffffffffffffff8fff01ffffff00013fff0fff := by decide +kernel
-- cancun instructions blob 445ff5c8a06ebd3aa46a43d211cc74bb005d03d2
example : opcodeMask .cancun = 0xa43f0000000000000000001fffffffffffffffffffff07ffffff00013fff0fff := by decide +kernel
-- prague instructions blob 445ff5c8a06ebd3aa46a43d211cc74bb005d03d2
example : opcodeMask .prague = 0xa43f0000000000000000001fffffffffffffffffffff07ffffff00013fff0fff := by decide +kernel
-- osaka instructions blob 0da72c8ea5c70a579edfa9510731c9c27687d09a
example : opcodeMask .osaka = 0xa43f0000000000000000001fffffffffffffffffffff07ffffff00017fff0fff := by decide +kernel

example : PureFork.run .shanghai [0x5c] {} 1 100 {} = .exceptional := by decide +kernel
example : PureFork.run .cancun [0x5c] {} 1 100 {} = .unsupported 0x5c := by decide +kernel
example : PureFork.run .prague [0x1e] {} 1 10 {} = .exceptional := by decide +kernel
example : PureFork.run .osaka [0x1e] {} 1 10 {} = .unsupported 0x1e := by decide +kernel
example (fork : Fork) : PureFork.run fork [0x5f,0x50,0] {} 3 4 {} = .finished 0 (.returned []) := rfl
example (fork : Fork) : PureFork.run fork [0x5f,0x50,0] {} 3 3 {} = .exceptional := rfl
example (fork : Fork) : PureFork.run fork [0x5f,0x50,0] {} 2 4 {} = .exhausted := rfl
end Solidity.Conformance.ForkFrameTests
