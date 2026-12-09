import PaperLib.Combinatorics.Sandpile.Abelian
import PaperLib.InformationTheory.Entropy.Shannon

open SimpleGraph InformationTheory

section SandpileRecurrentEntropy

variable {V : Type*} (G : SimpleGraph (Option V))
  [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Nonempty V]

/-- **D-004 (Monotonicity of Sandpile Transition Entropy along Evolution)**:
Whenever stable sandpile `c₂` is reachable from `c₁` under the Abelian sandpile Markov chain
(`(G.asmKernel hG).Reaches c₁ c₂`), the one-step Shannon transition entropy can only decrease:
`H(asmStepPMF c₂) ≤ H(asmStepPMF c₁)`. -/
theorem asmStepPMF_shannonEntropy_antitone_of_reaches
    (hG : G.Connected) {c₁ c₂ : G.StableSandpile}
    (hreach : (G.asmKernel hG).Reaches c₁ c₂) :
    pmfShannonEntropyReal (G.asmStepPMF hG c₂) ≤
      pmfShannonEntropyReal (G.asmStepPMF hG c₁) := by
  obtain ⟨e, he⟩ := (G.reaches_asmKernel_iff_exists_add hG c₁ c₂).mp hreach
  have hmap : G.asmStepPMF hG c₂ =
      (G.asmStepPMF hG c₁).map (fun x : G.StableSandpile ↦ G.detStab hG (x.1 + e)) := by
    rw [asmStepPMF_def, asmStepPMF_def, PMF.map_comp]
    congr 1
    funext v
    change G.detStab hG (c₂.1 + Pi.single v 1) =
      G.detStab hG ((G.detStab hG (c₁.1 + Pi.single v 1)).1 + e)
    rw [← he, ← G.detStab_add_left hG (c₁.1 + e) (Pi.single v 1),
      ← G.detStab_add_left hG (c₁.1 + Pi.single v 1) e, add_right_comm]
  rw [hmap]
  exact pmfShannonEntropyReal_map_le (G.asmStepPMF hG c₁) _

/-- **D-005 (Recurrent Sandpiles Globally Minimize One-Step Transition Entropy)**:
Every deterministically recurrent sandpile `c_rec` achieves the global minimum of one-step
Shannon transition entropy among ALL stable sandpile configurations `c₀` on `G`. -/
theorem asmStepPMF_shannonEntropy_recurrent_le
    (hG : G.Connected) {c_rec : G.StableSandpile}
    (hrec : G.IsDetRecurrent hG c_rec) (c₀ : G.StableSandpile) :
    pmfShannonEntropyReal (G.asmStepPMF hG c_rec) ≤
      pmfShannonEntropyReal (G.asmStepPMF hG c₀) := by
  have h1 : (G.asmKernel hG).Reaches c₀ (G.maxStableSandpile hG) :=
    G.reaches_maxStableSandpile hG c₀
  have h2 : (G.asmKernel hG).Reaches (G.maxStableSandpile hG) c_rec :=
    (G.isDetRecurrent_iff_reaches_from_maxStableSandpile hG c_rec).mp hrec
  exact asmStepPMF_shannonEntropy_antitone_of_reaches G hG (h1.trans h2)

/-- **D-006 (Graph-Invariant Theorem for Recurrent Sandpile Transition Entropy)**:
On any finite connected sinked graph `G`, all deterministically recurrent sandpile
configurations have the EXACT SAME one-step Shannon transition entropy. Thus, the recurrent
one-step transition entropy is a pure topological invariant of the graph `G`. -/
theorem asmStepPMF_shannonEntropy_eq_of_isDetRecurrent
    (hG : G.Connected) {c₁ c₂ : G.StableSandpile}
    (h₁ : G.IsDetRecurrent hG c₁) (h₂ : G.IsDetRecurrent hG c₂) :
    pmfShannonEntropyReal (G.asmStepPMF hG c₁) =
      pmfShannonEntropyReal (G.asmStepPMF hG c₂) :=
  le_antisymm
    (asmStepPMF_shannonEntropy_recurrent_le G hG h₁ c₂)
    (asmStepPMF_shannonEntropy_recurrent_le G hG h₂ c₁)

#print axioms asmStepPMF_shannonEntropy_antitone_of_reaches
#print axioms asmStepPMF_shannonEntropy_recurrent_le
#print axioms asmStepPMF_shannonEntropy_eq_of_isDetRecurrent

end SandpileRecurrentEntropy
