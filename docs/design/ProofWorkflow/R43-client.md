# R43 ordinary launch clients

R42 already retains the invocation at the allowed depth and threads the
current represented heap through the mutation series. R43 tests whether
that evidence can also discharge the launch ranges. The shared engineering
reference is 25/25/20/15/10/5, with this check focused on memory, evidence
reuse and calls.

## Paired comparison

Keep the complete OfferSeries statements and the rest of each proof fixed.
The original lower_history_within extracts a length bound from the initial
heap, transports legality to index fit, specializes offer fit, and builds
the launch with ram_arguments. Compare a shorter baseline that lets
ram_arguments do the arithmetic using local ranges. For ram_launch use
the current represented heap and current observation at the call boundary.

Use the independent Traversal increment helper as a scalar control. Given
room for x + 1, ordinary ram_arguments should already infer room for x.
Use the same FunctionLaunch statement in both trials. Neither trial
attempts to prove the helper's source contract from a launch.

## Integrated changes

The first scratch trial passed with
`ram_launch capacity, represented using [legal i hi, fits i hi]`.
The final OfferSeries proof uses only
`ram_launch capacity, represented using [fits i hi]`. The source proof
already used legal i hi once to show index validity in the current model.
Contents relates the model size to the view length. Reusing that index
avoids a second application of legal. The proof still supplies the
model index to lower_total, the current contents and represented memory,
and the update and cost proof. The diff against the original changed
only the import and these proof steps. All statements are identical.
The independent control uses `ram_launch capacity, memory` without a fact
list. Its ordinary comparator is already one line,
`exact ⟨capacity, by ram_arguments, memory⟩`. A shorter constructor alone
eliminates no scalar proof obligations. Both versions passed, so there
is no reason to migrate scalar-only clients on this evidence.

The Arguments manual retains the existing examples and adds a Transfer.put
launch. Destination validity concerns the represented heap. The slot bound
uses the destination length and the unrelated incoming value uses fits j hj.
The launch cannot replace the write's source preconditions.

## Comparison and validation

The original spent five lines on launch preparation and construction.
The shorter ordinary proof used three local facts and a one-line constructor
with ram_arguments. The facts were represented.view_length_lt applied to
observed.valid and capacity, observed.size_eq, and fits i hi. Using legal i hi
in place of the size equality also passed. The original transitivity
step was already unnecessary. The one-line launch saves explicit length
and size extraction and tuple assembly. No private adapter was added.

The initial public import was unavailable during staging. Once built, both
base trials and the manual passed. The final public build with readRanges
also passed the manual, scalar control and integrated mutation proof without
Lean errors or warnings. This client uses Contents and does not exercise
readRanges directly. Separate scratch #print axioms checks on all four
OfferSeries theorems and scalarControl reported only propext,
Classical.choice and Quot.sound.

Each module check used locked lean -j2 with one Lean worker setting.
Wall times exclude lock waiting and include imports. Final isolated checks
ran in order integrated 4.474 s, ordinary 4.590 s, ordinary 3.565 s,
integrated 3.205 s. The earlier two-fact trial varied from 2.878 s to
30.783 s. These few samples support no compile-time speed claim. The
measured improvement is the reduction in manual proof work.
