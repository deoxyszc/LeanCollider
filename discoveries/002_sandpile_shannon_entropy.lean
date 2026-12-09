import PaperLib.Combinatorics.Sandpile.Abelian
import PaperLib.InformationTheory.Entropy.Shannon

open SimpleGraph InformationTheory

section SandpileEntropy

variable {V : Type*} (G : SimpleGraph (Option V))
  [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Nonempty V]

/-- **D-002 (Abelian Sandpile × Shannon Entropy)**:
For any finite connected sinked graph `G` and any stable sandpile configuration `c`,
the Shannon entropy of one random grain drop (`asmStepPMF`) never exceeds `log |V|`. -/
theorem asmStepPMF_shannonEntropy_le_log_card
    (hG : G.Connected) (c : G.StableSandpile) :
    pmfShannonEntropyReal (G.asmStepPMF hG c) ≤ Real.log (Fintype.card V) := by
  have hunif : pmfShannonEntropyReal (PMF.uniformFintype V) = Real.log (Fintype.card V) :=
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype V)).2 rfl
  have hstep : G.asmStepPMF hG c =
      (PMF.uniformFintype V).map (fun v ↦ G.detStab hG (c.1 + Pi.single v 1)) := by
    rw [asmStepPMF_def, PMF.uniformFintype_def]
  rw [hstep, ← hunif]
  exact pmfShannonEntropyReal_map_le (PMF.uniformFintype V) _

/-- **D-003 (Maximum-Entropy Criterion for Sandpile Avalanches)**:
The one-step Abelian sandpile transition from `c` attains the maximum possible Shannon entropy
`log |V|` if and only if dropping a grain at distinct vertices never stabilizes to the same
configuration (i.e., avalanches are non-coalescing from `c`). -/
theorem asmStepPMF_shannonEntropy_eq_log_card_iff
    (hG : G.Connected) (c : G.StableSandpile) :
    pmfShannonEntropyReal (G.asmStepPMF hG c) = Real.log (Fintype.card V) ↔
      Function.Injective (fun v : V ↦ G.detStab hG (c.1 + Pi.single v 1)) := by
  have hunif : pmfShannonEntropyReal (PMF.uniformFintype V) = Real.log (Fintype.card V) :=
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype V)).2 rfl
  have hstep : G.asmStepPMF hG c =
      (PMF.uniformFintype V).map (fun v ↦ G.detStab hG (c.1 + Pi.single v 1)) := by
    rw [asmStepPMF_def, PMF.uniformFintype_def]
  have hsupp : (PMF.uniformFintype V).support = Set.univ := by
    ext v
    simp [PMF.uniformFintype_def]
  rw [hstep, ← hunif, pmfShannonEntropyReal_map_eq_iff, hsupp, Set.injOn_univ]

#print axioms asmStepPMF_shannonEntropy_le_log_card
#print axioms asmStepPMF_shannonEntropy_eq_log_card_iff

end SandpileEntropy
