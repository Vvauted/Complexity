# R72 held-out guard controls

After `r72-users` completed successfully, one locked slot 1 WSL
`lean -j2` pass imported the published programs. It passed without
warnings. The scratch proofs inferred both prices with
`ram_source_bounds_step` and reflexivity.

* With precondition `True`, `ReadGuards.Slots.lookup` retained the maximum
  of the zero return and the decoder path including `callCost`.
  Depth was `max 0 (max (decodeBudget.depth + 1) 0)`.
* [R72-fast](R72-fast.md) records the separate final-build checks on
  `Requests.submit`. Changing the view or heap blocked the skipped-helper
  proof. The view check now lives beside the heap and index controls.
* `List.Uncons.program .nat` retained the maximum of both option arms
  for an unknown root, including `readNodeCodeSize` on the present arm.
  With `args.head = none`, only the absent arm remained. Both depths
  reduced to zero.

Scratch `#print axioms` on `decodeBudget`, `unknownSlot`, `unknownRoot`
and `emptyRoot` reported only `propext`, `Classical.choice` and
`Quot.sound` for each.
