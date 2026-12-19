/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Examples.Language.SuffixAutomaton.Machine.Checks

/-! # Word ranges for the actual branch selected in a round -/

namespace Complexity.Language.Examples.SuffixAutomaton

open Ram.LanguageCompiler SAM.extend_loop1

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem bodyReady {xs : Buffer .nat} {last f b p q w limit cursor : Nat} {h : Heap}
    {a : Table} (seen : Seen xs f a h) (old : last < f) (binary : b < 2)
    (pos : p ≤ f) (target : q < f) (width : 4*xs.length+4 < 2^w)
    : Checks w limit cursor Body (entry xs last f b p q h) := by
  have room := seen.room
  have obs := seen.contents
  have size := obs.size_eq
  have fit : xs.length < 2^w := by omega
  have four : 4 < 2^w := by omega
  have three : 3 < 2^w := by omega
  have two : 2 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have bit : b < 2^w := by omega
  have lf : last < 2^w := by omega
  have pf : p < 2^w := by omega
  have qf : q < 2^w := by omega
  have ff : f < 2^w := by omega
  have cf : f+1 < 2^w := by omega
  have nf : f+2 < 2^w := by omega
  have ll : 4*last < 2^w := by omega
  have pp : 4*p < 2^w := by omega
  have pl : 4*p+1 < 2^w := by omega
  have pe : 4*p+2 < 2^w := by omega
  have pb : 4*p+2+b < 2^w := by omega
  have fl : 4*f < 2^w := by omega
  have fp : 4*f+1 < 2^w := by omega
  have cc : 4*(f+1) < 2^w := by omega
  have cl : 4*(f+1)+1 < 2^w := by omega
  have cz : 4*(f+1)+2 < 2^w := by omega
  have co : 4*(f+1)+3 < 2^w := by omega
  have ranges : ∀ v, v < a.size → v < 2^w ∧ v+1 < 2^w ∧
      4*v < 2^w ∧ 4*v+1 < 2^w ∧ 4*v+2 < 2^w ∧ 4*v+3 < 2^w := by
    intro v hv
    omega
  have zero := Nat.two_pow_pos w
  have loaded : ∀ {k v : Nat}, h.read xs k = .ok v →
      v < 2^w ∧ v+1 < 2^w ∧ 4*v < 2^w ∧ 4*v+1 < 2^w ∧
      4*v+2 < 2^w ∧ 4*v+3 < 2^w := by
    intro k v read
    obtain ⟨hi, rfl⟩ := obs.getElem_of_read read
    exact ranges _ (seen.small k hi)
  unfold Body
  refine Checks.bind (And.intro pf ff) (Checks.branch ?_ (Checks.bind (And.intro qf zero) (Checks.branch ?_ ?_)))
  · refine Checks.bind (And.intro four (And.intro lf ll)) (Checks.load fit ?_)
    intro n read
    obtain ⟨nv, nv', _⟩ := loaded read
    exact ⟨nv, Checks.bind (And.intro four (And.intro ff fl)) (Checks.bind (And.intro nv (And.intro one nv'))
      (Checks.save fit fl nv' (fun _ => Checks.update lf)))⟩
  · refine Checks.bind (And.intro pf zero) (Checks.branch ?_ ?_)
    · exact Checks.bind (And.intro four (And.intro ff fl)) (Checks.bind (And.intro fl (And.intro one fp))
        (Checks.save fit fp one (fun _ => Checks.bind (And.intro ff (And.intro one cf)) (Checks.finish cf))))
    · refine Checks.bind (And.intro four (And.intro pf pp)) (Checks.bind (And.intro pp (And.intro two pe)) (Checks.bind (And.intro pe (And.intro bit pb)) (Checks.load fit ?_)))
      intro dest read
      obtain ⟨d, _, dd, dl, dz, do'⟩ := loaded read
      refine ⟨d, Checks.bind (And.intro d zero) (Checks.branch ?_ ?_)⟩
      · refine Checks.bind (And.intro four (And.intro pf pp)) (Checks.bind (And.intro pp (And.intro one pl)) (Checks.load fit ?_))
        intro up readUp
        have u := (loaded readUp).1
        exact ⟨u, Checks.bind (And.intro four (And.intro pf pp)) (Checks.bind (And.intro pp (And.intro two pe)) (Checks.bind (And.intro pe (And.intro bit pb))
          (Checks.save fit pb ff (fun _ => Checks.update u))))⟩
      · refine Checks.bind (And.intro four (And.intro pf pp)) (Checks.load fit ?_)
        intro n rn
        obtain ⟨nv, nv', _⟩ := loaded rn
        refine ⟨nv, Checks.bind (And.intro four (And.intro d dd)) (Checks.load fit ?_)⟩
        intro m rm
        have mv := (loaded rm).1
        refine ⟨mv, Checks.bind (And.intro nv (And.intro one nv')) (Checks.bind (And.intro nv' mv) (Checks.branch ?_ ?_))⟩
        · exact Checks.bind (And.intro four (And.intro ff fl)) (Checks.bind (And.intro fl (And.intro one fp))
            (Checks.save fit fp d (fun _ => Checks.bind (And.intro ff (And.intro one cf)) (Checks.finish cf))))
        · refine Checks.bind (And.intro ff (And.intro one cf)) (Checks.bind (And.intro four (And.intro d dd)) (Checks.bind (And.intro dd (And.intro one dl)) (Checks.load fit ?_)))
          intro parent rp
          have pv := (loaded rp).1
          refine ⟨pv, Checks.bind (And.intro four (And.intro d dd)) (Checks.bind (And.intro dd (And.intro two dz)) (Checks.load fit ?_))⟩
          intro left rl
          have lv := (loaded rl).1
          refine ⟨lv, Checks.bind (And.intro four (And.intro d dd)) (Checks.bind (And.intro dd (And.intro three do')) (Checks.load fit ?_))⟩
          intro right rr
          have rv := (loaded rr).1
          refine ⟨rv, Checks.bind (And.intro four (And.intro cf cc)) (Checks.bind (And.intro nv (And.intro one nv')) (Checks.save fit cc nv' (fun _ => ?_)))⟩
          refine Checks.bind (And.intro four (And.intro cf cc)) (Checks.bind (And.intro cc (And.intro one cl)) (Checks.save fit cl pv (fun _ => ?_)))
          refine Checks.bind (And.intro four (And.intro cf cc)) (Checks.bind (And.intro cc (And.intro two cz)) (Checks.save fit cz lv (fun _ => ?_)))
          refine Checks.bind (And.intro four (And.intro cf cc)) (Checks.bind (And.intro cc (And.intro three co)) (Checks.save fit co rv (fun _ => ?_)))
          refine Checks.bind (And.intro four (And.intro d dd)) (Checks.bind (And.intro dd (And.intro one dl)) (Checks.save fit dl cf (fun _ => ?_)))
          exact Checks.bind (And.intro four (And.intro ff fl)) (Checks.bind (And.intro fl (And.intro one fp)) (Checks.save fit fp cf (fun _ => Checks.update d)))
  · refine Checks.bind (And.intro pf zero) (Checks.branch (Checks.bind (And.intro ff (And.intro two nf)) (Checks.finish nf)) ?_)
    refine Checks.bind (And.intro four (And.intro pf pp)) (Checks.bind (And.intro pp (And.intro two pe)) (Checks.bind (And.intro pe (And.intro bit pb)) (Checks.load fit ?_)))
    intro dest rd
    have d := (loaded rd).1
    refine ⟨d, Checks.bind (And.intro d qf) (Checks.branch ?_ (Checks.bind (And.intro ff (And.intro two nf)) (Checks.finish nf)))⟩
    refine Checks.bind (And.intro four (And.intro pf pp)) (Checks.bind (And.intro pp (And.intro one pl)) (Checks.load fit ?_))
    intro up ru
    have u := (loaded ru).1
    exact ⟨u, Checks.bind (And.intro four (And.intro pf pp)) (Checks.bind (And.intro pp (And.intro two pe)) (Checks.bind (And.intro pe (And.intro bit pb))
      (Checks.bind (And.intro ff (And.intro one cf)) (Checks.save fit pb cf (fun _ => Checks.update u)))))⟩

end Complexity.Language.Examples.SuffixAutomaton
