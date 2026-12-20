# R82 Selecting the entry proof

## Where existing selection stops

`Observations.selectFacts` takes the selected proof and its immediate proof fields. `expose_observations` simplifies those terms and recurses through remaining conjunctions. It does not select each resulting record again. `+scalars` handles product, embedding and scalar vocabulary. `SourceInput.unpack` also follows conjunctions. None of these traversals follows a record field through another record automatically.

For Splay the generated source input at the actual arguments contains two coordinate equalities and `Input key keys left right tree heap`. The missing leaf of `splayCostPre` is `Rep key keys left right heap tree`. It is obtained from the proof path `input.2.2.represented`. Selecting the inner record directly is adequate today. The two R79 launches already receive that record, so they gain nothing from deeper search. A caller holding only the generated contract would otherwise name the nested field or destructure the generated tuple.

## Independent caller

In `OfferSeries.lean`, `LowerPost` contains `update : xs.CellUpdate h finish a i … (min old v)`. At a repeated index the next `lower_total` input needs `xs.Contents finish next ∧ i < next.size`. After rewriting by `post.next_eq` and `Array.size_set`, the contents leaf is `post.update.contents`. The index is `post.index_lt`. The former crosses two records, with a dependent index proof. The named model equality still needs an explicit rewrite. The history itself already has `history.valid` for a boundary, so keep that direct route when available.

## Recommendation

Keep one-layer observation unchanged. For a determined missing leaf try bounded, opt-in projection from the selected proof only. Permit a conjunction spine and proof-valued record fields, retaining intermediate proofs. The examples need two conjunction edges then one field, or two record fields. Stop on a matching type under definitional equality with the caller's variables fixed. Avoid flooding the context with every field of unrelated launches.

Do not open existentials or invoke implications. Do not choose a tree, heap, index, price or width by unification. Preserve the exact view order and heap. A cell update can leave the heap unchanged and cannot prove a real store or separation. The Splay representation alone does not supply uniqueness, separation, capacity or argument width. Prefer ordinary named projections for a single stable field. The benefit is insulation from changing generated tuple paths across several obligations.

## Probe status

The existing R79 checks establish the difference between selecting the packed source proof and selecting its inner record. This pass inspected the public implementations and staged private checks for `expose_observations` with the generated environment rules, `+scalars`, the repeated offer, swapped tree views and the wrong heap. Slot 1 remained busy (lock status 75). No new Lean or axiom result is claimed for these probes.

## r82-fields

The initial full launch selected only `packed : Implementation.splay_onArgs … (Implementation.splay_args keys left right (root tree) query) heap`. The first failed leaf was `Rep key keys left right heap tree`. Writing `args` for those generated arguments, the actual projected type was `Rep key args.head args.tail.head args.tail.tail.head heap tree`. For `raw := packed.2.2.represented`, `with_reducible exact raw` failed and ordinary `exact raw` succeeded. Changing only the type of the packed proof to the definitionally equal conjunction of the coordinates and `Input` let the entire launch succeed. No field was supplied separately. A targeted default-transparency leaf comparison in a fresh metavariable depth would avoid that normalization while keeping traversal bounded.

The Offer proof passed in the same initial run. The named `next` requires the author's model equality. Once rewritten, selection supplies both the updated snapshot and the original index bound. The old heap and the next index were refused.

The initial [checked guide](../../ComplexityDocs/Verification/SelectedInputs.lean) used a single `change` of generated coordinates. The full launch passes `packed` to totality and selects only that proof for the paired resource input. Coverage, original capacity and `Within depth` remain explicit. Swapped columns and an incremented query failed. Selecting only `post.index_lt` in the Offer case failed despite the full record being local.

Private controls also selected a conjunction containing `LowerPost` and proved the literal updated array and bound directly, without a model rewrite. Unsupported value range, separation and a real store equation were rejected. Three nested `Fact` wrappers around the same postcondition stopped the repeated-record search. Selecting `nested.out.out` succeeded. This exercises the branch limit after the initial selection includes immediate fields.

Slot 1 checked the Windows guide in scratch against pinned WSL imports with `LEAN_NUM_THREADS=1` and `lean -j2 -R docs`. Final checks passed without warnings. Scratch `#print axioms` for both guide proofs and the independent conjunction and repeated-record probes reported only `propext`, `Classical.choice` and `Quot.sound`.

## r80-lengths resolves generated coordinates

Removed the manual `change`. The unmodified `Implementation.splay_onArgs` proof now supplies the representation through `ram_call_input using [packed]` in the complete launch. The Offer model rewrite remains necessary. All prior rejection controls and both private nested-record probes passed on slot 1 without warnings. Scratch `#print axioms` for `launchSplay`, `nextOffer`, `repeated` and `repeatedRecord` reported only `propext`, `Classical.choice` and `Quot.sound`.
