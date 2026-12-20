# R42 single-call evidence

The existing runner already proves an invocation at the launch allowance.
The typed result hides this index, and its two constructors previously repeated
the result packaging. Preserve both old interfaces and records. Add Within
to the same outcome, then attach the separate cost proof through its bodyTime.
The two compatibility projections discard only the new evidence. This slice
emphasizes evidence reuse and call composition in the engineering split.
Physical address bounds and series propagation belong to the next consumers.

## Changes and costs

* `FunctionRealizable.execute_within` supplies the outcome, postcondition
  and `outcome.Within depth`. Its fields `capacity` and `invocation` use the
  launch allowance and the exact same entry, arguments, return and finish.
* `FunctionRealizable.execute_le_within` inserts the step bound before
  Within. It reuses the first theorem. Both legacy statements match their
  previous text and project away Within.
* In this file the number of explicit runner theorem applications fell
  from two to one, as did the number of typed result constructions. A caller
  retaining Within no longer has to recover the launch depth from an
  existential or identify a second invocation. There is no runtime saving
  claimed. Callers still supply launch, feasibility and correctness, plus
  cost evidence only when requesting a bound.
* Internally the cost proof still obtains a realized source execution and
  its cost, equates its body time with the stored observation by injectivity,
  and applies monotonicity of the ABI charge. This repeats the time argument
  of the lower-level runUntil_le at the typed interface. It selects no
  second runner result and adds no private adapter or import.

## Validation

No Lean failures or warnings in the direct pinned module check. A separate
scratch copy with `#print axioms` for Within and all four execute theorems
reported only propext, Classical.choice and Quot.sound. Both checks ran
under the build lock with Lean -j2. An initial PowerShell wildcard search
failed and was repeated against the compiler directory. Shared builds,
negative client checks and actual address bounds remain with their owners.
