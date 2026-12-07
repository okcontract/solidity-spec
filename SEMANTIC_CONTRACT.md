# Semantic contract: Solidity 0.8.36 / Cancun

`Solidity.Observation` defines the observation records and relations used by
this model's source/target interfaces. The target is pinned in `target.json`.

## Release domain and reference authority

The package contains resolved scalar and aggregate operations, an effectful
continuation machine, typed certificate interfaces and partial Cancun target
semantics. Inputs include explicit nominal registries, typed trees, function
tables and represented initial states. [SCALARS.md](SCALARS.md),
[SAFETY.md](SAFETY.md) and [PILOT.md](PILOT.md) state the corresponding input
contracts and proved conclusions.

The independently maintained language documentation, upstream type rules and
Cancun execution reference are pinned in [references/lock.json](references/lock.json).
Reference snapshots retain their upstream source identities and licenses.
The retained type/contract documentation indexes are labeled `indexOnly`;
their unbundled chapters are not part of the reference corpus. A content hash
establishes identity, not semantic adequacy.

The [paper](paper/solidity-semantics.pdf) states the kernel trust assumptions,
source/artifact-binding conditions and scope of the formalization. Source
syntax, model execution and exact artifact preservation are distinct contracts.

The closed effect proofs pair two exact Solidity function bodies with resolved
effect-machine programs. Both pass program and function admission. From an
empty initial world the loop can return five. Aliased memory permits both a
checked overflow and a return of 2^255 under the source operand-order rules.
Each result includes the final observable world. A compiler client must bind
its submitted source bytes to the paired body and its artifact outcome to a
permitted execution. [Closed effect proofs](Solidity/Conformance/ClosedEffects.lean)

## Outcomes and observations

`Halt` distinguishes returned bytes, reverted bytes and EVM exceptional halt.
A Solidity panic is its ABI-encoded revert bytes; an observer cannot distinguish
it from an explicit revert producing the same bytes. Parse/type rejection,
unsupported modeling, invalid context, compiler failure and interpreter
exhaustion are not halts. `Attempt` and `Corresponds` prevent two exhausted or
unsupported runs from witnessing preservation. A separate progress/adequacy
proof must establish completion in the claimed domain.

`Record` observes the halt, balances/nonces/code, account existence, persistent
and transient storage, logs, account lifecycle and ordered call/creation/log
actions. `Lifecycle` records creation, touching and pending deletion; these are
needed for Cancun creation/deletion rules and are not inferred from an empty
code string or zero balance. `World.other` is not an escape hatch:
clients must show that no relevant effect is hidden in that projection.
Storage account keys in the observation are canonical 160-bit addresses.

`Rel functional` compares invocation state and ordered actions. `Rel metered`
also compares gas remaining, refunds, gas readings and access warmth.
`Rel representation` additionally compares the bound executing/creation bytes
and immutable values. `TraceRel` compares successive invocations; transaction
boundaries must be identified by the client. These relations are equivalences
on completed records and the stronger profiles imply weaker ones.

The functional profile requires a justified `Admissible` capability summary:
no gas-sensitive behavior, code introspection, raw representation observations
or unknown foreign context. Metered permits gas sensitivity but still excludes
unmodeled representation dependencies. Representation permits those features
only with an actual execution/representation theorem. `Admissible` is a
restriction on a proved summary, not a trusted Boolean analysis result. Internal
helper calls need not be external `Action.enterCall` events. Raw PC, memory,
stack or code observations in assembly require a bound target representation.

Exact gas and code equality are contracts for one bound compilation. Optimizer
variants need not have equal costs or byte strings. A source model with no
costed lowering cannot claim `Rel metered` by choosing arbitrary gas answers.
Out-of-gas is exceptional halt, never interpreter exhaustion. Functional
preservation requires resource adequacy for both completed executions; it does
not erase an actual target out-of-gas into successful source execution.

## Invocation and transaction boundaries

A callee failure restores its entry snapshot of storage, balances, account
creation/code, lifecycle, logs and transient storage. `failedInvocation`
records that snapshot; `failedInvocation_restores` is the projection theorem,
not a proof that every machine transition implements rollback. Consumed gas
is not restored. Refund/warmth rollback must follow the pinned EVM frame rules,
not a blanket copy of every field. A caught revert restores the callee boundary,
not its caller's earlier writes. A parent revert rolls back successful children.

The root boundary begins **after transaction admission and intrinsic-gas
accounting, before message execution**. The transaction sender nonce and gas
escrow already charged by admission are outside the invocation snapshot. Root
failure does not undo those admission effects. Fee settlement, refund caps,
base/blob fee burning and miner payments are outside this release profile;
their input/output interface is gas consumed, refund counter, effective prices
and final message outcome. Whole-transaction equivalence is outside this profile. Transient storage starts empty at root entry and is
cleared at transaction completion, including failure, never on a successful
nested return. `transaction_transient_cleared` states the clear operation.

`Contract.Evm.MessageCall` models the Cancun CALL prelude after stack and
memory-range decoding. The `admitRanges` entry computes both memory expansions from the decoded word
ranges and the current memory size. The caller supplies account warmth, liveness,
depth and available balance. A successful quote records the
parent's reserved gas and the child's allowance including any value stipend.
For a zero-value CALL at admitted depth, `admits_budget` gives a sufficient
initial gas allocation for any word-sized child allowance and any finite
parent continuation budget. The resume rules consume the post-warming, pre-transfer snapshot. They commit
a returning child's state, restore that snapshot on revert or exception, and
propagate unsupported execution, exhausted proof fuel and invalid gas reports.
The nested rule lets the caller observe a child's committed effects before the
caller itself reverts. Its installed-code adapter runs `Stateful.executeCall`
on the code in the world at the selected address. The CALL, STATICCALL and DELEGATECALL transition in `MessageOpcode.step` decodes the parent stack
at its current program counter, computes the cold or warm cost and forwards the
result to an arbitrary child scheduler. Its installed-code interpreter
`executeMessage` enters the target account and shares committed storage and
access sets across subsequent calls. It distinguishes exceptional halt, exhausted
fuel and unsupported opcodes or precompiles. Its starting state assumes an
admitted transaction after intrinsic gas. Opcode agreement with the full Cancun
reference and unbounded termination remain open.
[EIP-211 returndata](https://eips.ethereum.org/EIPS/eip-211) · [EIP-2929 access sets](https://eips.ethereum.org/EIPS/eip-2929)
[Reference gas calculation](references/execution-specs/src/ethereum/forks/cancun/vm/gas.py) ·
[Reference CALL](references/execution-specs/src/ethereum/forks/cancun/vm/instructions/system.py)

DELEGATECALL loads the library bytes from the code account and executes them
in the enclosing storage and address context. It preserves the original caller,
value and static flag, warms the code account, and enters with no second value
transfer. Each frame keeps its executing image across recursive calls.
`createMessage` runs initcode with empty calldata from an admitted fresh
account, then applies the Cancun code-deposit charge, size and prefix checks.
It publishes constructor storage and runtime code together on success. The
enclosing scheduler supplies address derivation, creator nonce, funds, depth
and the post-warming snapshot. For a top-level creation transaction, admission
checks the initcode length and deducts two gas per 32-byte word before this
frame. An exceptional deposit discards the staged account, including constructor
storage writes. [Delegate message context](https://eips.ethereum.org/EIPS/eip-7) ·
[Contract nonce](https://eips.ethereum.org/EIPS/eip-161) ·
[Rejected runtime prefix](https://eips.ethereum.org/EIPS/eip-3541) ·
[Initcode admission](https://eips.ethereum.org/EIPS/eip-3860) · [Reference call and creation instructions](references/execution-specs/src/ethereum/forks/cancun/vm/instructions/system.py) · [Reference code deposit](references/execution-specs/src/ethereum/forks/cancun/vm/interpreter.py)

## Environment contract

A theorem must quantify over the same explicit, valid context on both sides:
canonical caller/origin/recipient/coinbase addresses; call value and calldata;
static flag, depth, remaining gas; chain ID; block number, timestamp, gas limit,
base fee and `prevrandao`; effective transaction gas price; blob versioned hashes
and blob base fee; recent block hashes; pre-state accounts and storage; and the
initial access list. Word quantities have their specified 256-bit bounds,
nonces 64-bit bounds and addresses 160-bit bounds. Depth starts within the EVM
limit, gas is nonnegative and within the transaction/block allocation, and
value transfer must not invent balances or overflow them. Static propagation,
call ownership and creation collisions are execution rules, not caller wishes.

The pure frame interpreter also has separate Shanghai, Cancun, Prague and
Osaka opcode tables. It distinguishes an unassigned opcode's exceptional halt
from an assigned instruction outside its interpreter. The four tables are
checked over all 256 bytes against execution-specs revision
`a7dbafac0c0ec82e7b2e20959cc7c00ce958442a`. The shared arithmetic,
stack, jump, environment, memory, copy, return and revert instructions use
the same handler bodies and gas tiers. Prague's buffer reader explicitly
converts the sliced bytes to bytes before zero-padding. The frame theorems
assume transaction admission and an effective executing code image, including
any fork-specific delegation lookup. They concern VM gas after intrinsic
deductions. Transaction fees, calldata floors, blob costs and settlement
remain with the enclosing transaction specification.
[Execution specifications](https://github.com/ethereum/execution-specs/tree/a7dbafac0c0ec82e7b2e20959cc7c00ce958442a/src/ethereum/forks)

The message interpreter carries transient storage in the frame snapshot.
A new transaction clears it. TLOAD and TSTORE charge 100 gas, and TSTORE
faults in static execution. Delegation retains the caller's storage owner.
A reverted child restores transient writes together with its other frame
effects. [EIP-1153](https://eips.ethereum.org/EIPS/eip-1153)

The read-only byte interpreter executes CALLDATACOPY as well as CODECOPY.
Both charge the base, per-word and memory-expansion costs. Each selects its
own input buffer and writes zero beyond the end of that buffer.
[Reference instructions](references/execution-specs/src/ethereum/forks/cancun/vm/instructions/environment.py)

BALANCE, EXTCODESIZE and EXTCODEHASH take the low 160 bits of the operand.
The interpreter charges 2,600 gas for a cold account and 100 for a warm one,
then carries the updated access set in the frame snapshot. It checks the
representation bounds of the account fields before converting them. An empty
account has a zero code hash. A funded account with empty code has the Keccak
hash of the empty byte string. [EIP-1052](https://eips.ethereum.org/EIPS/eip-1052)
and [EIP-2929](https://eips.ethereum.org/EIPS/eip-2929).

A checked prefix of ordinary message-frame instructions records each GAS value
after its own charge. The continuation theorem resumes from the complete parent
state with the exact remaining gas and interpreter fuel. A call, halt, failed
guard or unsupported instruction ends prefix admission.

At a funded zero-value CALL or STATICCALL, a fixed source oracle and target
scheduler can represent arbitrary foreign code, including reentry. Their child
request must agree on caller, code and storage address, input, value, depth,
gas and inherited read-only mode. Successful read-only execution preserves
the world. Revert and exceptional halt discard even arbitrary speculative
writes. The parent retains the returned gas, success bit, full returndata and
the portion copied into its memory. Resource exhaustion supplies no response.

The chain supplies an authenticated header/history and an admitted transaction.
The header/transaction pair must satisfy Cancun's fork/admission rules in the
pinned execution specification (including blob version and count restrictions,
fee affordability, nonce, intrinsic gas and block limits). This project does
not prove consensus/header validity. BLOCKHASH's 256-block window, unavailable
hashes, BLOBHASH's out-of-range zero, and BLOBBASEFEE's fee calculation are
execution obligations; supplying arbitrary per-query answers is insufficient.
The environment remains fixed during an invocation except for explicitly
modeled world/resource transitions. Foreign code is executed in the same world
or satisfies a named, quantified context contract. An arbitrary callback is
conditional reasoning, not closed Solidity semantics.

## Refinement obligation

The ordered message observer records admitted child entries, their nested
actions and terminal exits before continuing in the caller. Calls made inside
a later-reverted frame remain observable. An unsupported instruction or
exhausted execution cannot yield a completed observation.

The funded source evaluator passes both the original call kind and the inherited
read-only flag to the oracle. A zero-value CALL inside a static parent therefore
retains its CALL identity, and neither it nor STATICCALL can commit foreign
writes. The instruction correspondence includes the actual source evaluator
when its input and output memory ranges materialize. [EIP-214](https://eips.ethereum.org/EIPS/eip-214)

For an admitted source bundle/settings, exact bound creation/runtime artifact,
related initial representations and an admissible environment/profile, every
completed target trace must have a permitted source trace related by
`TraceRel`. The quantification is over target behavior, not one selected test
trace. Initialization, linking, constructor arguments and installed runtime
are included in the artifact relation. Source operand-order choices are the
permitted relation, independently of an interpreter's strategy.

Elaboration correctness, representation correctness, execution simulation,
resource adequacy, progress and context composition are separately discharged
premises. None may be named merely “Solidity behavior” or “compiler correctness.”
A finite test suite cannot discharge a universal premise. Infinite execution
requires a separate divergence-sensitive relation; finite `TraceRel` makes no
termination or infinite-trace claim. Full transaction settlement, consensus,
networking and cryptographic security are outside this profile. Cryptographic
functions still require concrete functional meanings; Keccak injectivity is
not assumed.

### Unused internal functions

`Contract.Interaction.FunctionPruning.prune` permits deleting internal functions
when every call from the entry block and every retained helper refers to a kept
name. The check follows both branches, loop bodies and loop post blocks.
For each fuel, initial state and external oracle, the two executions have the
same result, including effects, abrupt control, errors and resource exhaustion.
A compiler client must establish the retained declarations and the use condition
for its actual input.
