# R79 Splay launch

The sequence uses one allowance `nodes / 2` across all invocations. Keep the tree-specific comparison from `splayDepthBound_le_numNodes` and node-count preservation. Keep the represented memory, code capacity and argument ranges in `FunctionLaunch`. Pass `.of_all (program_rangePreserving w)` explicitly. Use the same outcome for `Post`, the instruction estimate and `Within`. The sequence scheduler and union of memory accesses stay unchanged.

The single-call `splay_execute` already launches at exactly `splayDepthBound tree`. It can reuse the paired proof at reflexive capacity and retain both public step inequalities. `splay_realizable` has no particular launch, so its general argument remains separate.

## Entry evidence

Both launches use `(splay_workDepth_at key query tree).execute_covered_within` and the existing `splay_total`. They pass `⟨rfl, rfl, input⟩` for the source domain and `(by with_observations [input] => ram_call_input)` for the resource domain. The shared rule handles realization, lifting the depth to the launch allowance and applying the cost to that invocation. No new local helper. Constructing the sequence launch itself still uses `input.represented` for `splay_args_fits` and the four word bounds.

In a private copy the explicit resource tuple `⟨rfl, rfl, input.represented⟩` also succeeded. With only the source record, the default alternatives of assumption or truth failed, as did plain `ram_call_input`. Selecting the record exposed its representation and both coordinate equalities closed by reflexivity. With only the generated `splay_onArgs` source precondition, selecting the outer conjunction failed. Destructuring it as `⟨_, _, current⟩` and selecting `current` succeeded. Selection exposes one layer.

## Checks

One more private sequence launch used `(by ram_call_input)` for the source argument and selected the record for the resource argument. Both succeeded without manually projecting contract inputs. Before constructing the launch, the selected input tactic failed to supply a withheld query width, to prove the common depth after clearing the size equality and its derived comparison, or to satisfy the same resource predicate at `query + 1`. These check the input solver. The public call keeps the transparent source tuple. This control passed without warnings and used the same standard axioms.

Checked the two launch proofs together, then the full Windows files separately in private slot 1 against pinned `r79-pair` with `LEAN_NUM_THREADS=1` and `lean -j2`. No warnings. Scratch `#print axioms` on the explicit and source-only controls, `splay_realizable`, both launch theorems, `Complete.run_with_space` and both public sequence theorems reported only `propext`, `Classical.choice` and `Quot.sound`.
