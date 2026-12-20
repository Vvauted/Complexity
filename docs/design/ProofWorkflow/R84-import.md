# R84 Author import

The [checked guide](../../ComplexityDocs/Verification/AuthorImport.lean) imports only `Complexity.Program.Automation`. It declares a reader and a caller that adds two readings. Neither a program nor its contracts are imported from an example. The guide uses no options. The direct import search in the library, examples and manual also found the root `Complexity.lean` aggregator. It was left untouched.

## Contracts and budget

`source_replay` checks the reader equation at a known input. `source_path +access` constructs the read and `source_path calls` uses the same reader contract twice. The unchanged heap lets the second call use the same snapshot. Both indices need a bound even though they can coincide. The local conditional budget uses one source proof and one resource certificate for both calls. The inferred depth is one. Dropping the second bound in `#check_failure` produced the expected missing selected call input `arg✝ < a.size`. The budget remains conditional on realization. A launch would still need sufficient word range for the sum and the actual memory and stack evidence.

## Independent scope check

A separate private file with the same sole import checked a `program%` array lookup. With `open scoped Complexity.Program.ArrayCertificates`, `program_array_input`, `program_wrapper_measured` and `program_cost_arith` proved its body bound. The same tactic sequence failed after leaving that scope. The scope remains opt-in. No extra import was necessary.

Also checked `ram_cost_eq` on the emitted size of a successor, `FunctionWorkDepth.of_uniform_depth`, a Boolean `branch_induction` with two `branch_case` handlers, `ram_call_input using` on a cell update and `ram_source_safe using` on a bounded read. No command or syntax conflict surfaced. The read needed its own value bound.

## Validation

The Windows and pinned WSL author entry matched. Private slot 1 ran `LEAN_NUM_THREADS=1 lean -j2` with `-R docs` for the copied guide. Both files passed. In scratch the ordered conditional budget with two contract pairs had the same work as the local budget by reflexivity. The expected negative diagnostic printed an incomplete term during error recovery. No such term was accepted. Scratch `#print axioms` covered the replay, helper and caller contracts, both budgets, ordered variant and all independent proofs. The Boolean proof was axiom-free. All others used only members of `propext`, `Classical.choice` and `Quot.sound`.
