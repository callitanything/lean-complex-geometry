module

public import ComplexGeometry.LineBundle.Log.Basic
import ComplexGeometry.Manifold.Function.HolomorphicLog

/-!
# Integral differences of logarithms on the nonzero locus of a section

On a refinement, the normalized logarithms of a nowhere vanishing
holomorphic section turn the additive logarithms of the transitions
into a locally constant cocycle of integers.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

namespace LogAtlas

open ANNS.LineClass
open scoped Classical

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}

/-- Logarithms of the coefficients of a section over an open set, on
a common refinement of the section domain and the chosen line atlas. -/
structure SectionLogs (c : L.LogAtlas) (s : M → ℂ) (V : Opens M) where
  U : V → Opens M
  mem : ∀ i, i.val ∈ U i
  le : ∀ i, U i ≤ V ⊓ c.U i.val
  log : V → M → ℂ
  regular : ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (log i) (U i)
  exp : ∀ i x, x ∈ U i → (Exp (log i x)).val = L.coeff s (L.indexAt i.val) x

variable (c : L.LogAtlas) {s : M → ℂ} {V : Opens M}

theorem nonempty_sectionLogs (hs : ∀ i,
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff s i) (↑V ∩ ↑(L.domain i)))
    (hn : ∀ x ∈ V, s x ≠ 0) : Nonempty (c.SectionLogs s V) := by
  classical
  have hex (i : V) : ∃ (U : Opens M) (g : M → ℂ), i.val ∈ U ∧
      (U : Set M) ⊆ V ∩ c.U i.val ∧ ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g U ∧
      ∀ x ∈ U, (Exp (g x)).val = L.coeff s (L.indexAt i.val) x := by
    apply exists_local_holomorphic_log (V.isOpen.inter (c.U i.val).isOpen)
      ((hs _).mono (fun x hx ↦ ⟨hx.1, c.le i.val hx.2⟩)) _ ⟨i.property, c.mem i.val⟩
    intro x hx
    exact (L.coeff_eq_zero_iff s (c.le i.val hx.2)).not.mpr (hn x hx.1)
  choose U g hmem hle hreg he using hex
  exact ⟨⟨U, hmem, hle, g, hreg, he⟩⟩

theorem nonempty_sectionLogs_of_section (t : L.sections) (hn : ∀ x ∈ V, t.val x ≠ 0) :
    Nonempty (c.SectionLogs t.val V) := by
  apply c.nonempty_sectionLogs _ hn
  intro i
  exact (t.property i).mono Set.inter_subset_right

namespace SectionLogs

variable {c} (a : c.SectionLogs s V)

theorem iSup_eq : iSup a.U = V := by
  apply le_antisymm
  · apply iSup_le
    intro i
    exact (a.le i).trans inf_le_left
  · intro x hx
    exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, a.mem ⟨x, hx⟩⟩

/-- The integral difference between the transition and the section logarithms. -/
def jump (i j : V) (x : M) : ℤ :=
  if h : ∃ n : ℤ, c.log i.val j.val x - a.log i x + a.log j x = n then h.choose else 0

theorem cast_jump {i j : V} {x : M} (hi : x ∈ a.U i) (hj : x ∈ a.U j) :
    (a.jump i j x : ℂ) = c.log i.val j.val x - a.log i x + a.log j x := by
  have hi' := a.le i hi
  have hj' := a.le j hj
  have he : Exp (c.log i.val j.val x - a.log i x + a.log j x) = 1 := by
    apply Units.ext
    rw [ANNS.LineClass.exp_add, ANNS.LineClass.exp_sub]
    change (Exp (c.log i.val j.val x)).val / (Exp (a.log i x)).val *
      (Exp (a.log j x)).val = 1
    rw [c.exp i.val j.val x hi'.2 hj'.2, a.exp i x hi, a.exp j x hj]
    rw [L.coeff_change s (c.le j.val hj'.2) (c.le i.val hi'.2)]
    have hn : L.coeff s (L.indexAt j.val) x ≠ 0 := by
      rw [← a.exp j x hj]
      exact Units.ne_zero _
    have hf := L.factor_ne_zero (c.le j.val hj'.2) (c.le i.val hi'.2)
    field_simp
  have h := (exp_one_iff _).mp he
  simp only [jump, dite_eq_left h]
  exact h.choose_spec.symm

theorem continuousOn_jump (i j : V) :
    ContinuousOn (a.jump i j) (↑(a.U i) ∩ ↑(a.U j)) := by
  apply Complex.isClosedEmbedding_intCast.isEmbedding.continuousOn_iff.mpr
  have hsub : (↑(a.U i) ∩ ↑(a.U j) : Set M) ⊆ (↑(c.U i.val) ∩ ↑(c.U j.val)) :=
    fun x hx ↦ ⟨(a.le i hx.1).2, (a.le j hx.2).2⟩
  have hc : ContinuousOn (fun x ↦ c.log i.val j.val x - a.log i x + a.log j x)
      (↑(a.U i) ∩ ↑(a.U j)) := by
    exact (((c.regular i.val j.val).continuousOn.mono hsub).sub
      ((a.regular i).continuousOn.mono Set.inter_subset_left)).add
      ((a.regular j).continuousOn.mono Set.inter_subset_right)
  apply hc.congr
  intro x hx
  exact a.cast_jump hx.1 hx.2

theorem jump_add {i j k : V} {x : M} (hi : x ∈ a.U i) (hj : x ∈ a.U j)
    (hk : x ∈ a.U k) : a.jump i j x + a.jump j k x = a.jump i k x := by
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [a.cast_jump hi hj, a.cast_jump hj hk, a.cast_jump hi hk]
  have h := c.add i.val j.val k.val x (a.le i hi).2 (a.le j hj).2 (a.le k hk).2
  linear_combination h

end SectionLogs

end LogAtlas

end ComplexGeometry.LineCocycle
