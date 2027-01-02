module

public import ComplexGeometry.AnalyticSet.Basic
import ComplexGeometry.AnalyticSet.Complement.AnalyticHomology
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
public import ComplexGeometry.AnalyticSet.Period.DiscPeriodTest

/-!
# Complements of closed analytic subsets

Use the same Banach target for all charts, even if the number of local
equations is unbounded. Only finitely many coordinates are used at a time.
-/

public section

open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] {U : Opens M}

theorem IsAnalyticSubset.isAnalyticComplement
    (h : IsAnalyticSubset E ((U : Set M)ᶜ : Set M)) :
    IsAnalyticComplement E (lp (fun _ : ℕ ↦ ℂ) 1) U := by
  intro x _
  obtain ⟨n,g,hg,he⟩ := h.chart_equations x
  let L := fun i : Fin n ↦ lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 1 i.val
  let f := fun z ↦ ∑ i : Fin n, L i (g i z)
  have ha : AnalyticAt ℂ f (chartAt E x x) :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ ((L i).analyticAt _).comp (hg i)
  have hf (z : E) : f z = 0 ↔ ∀ i, g i z = 0 := by
    constructor
    · intro hz i
      have he : f z i.val = 0 := hz ▸ rfl
      rw [show f z = ∑ j : Fin n, L j (g j z) from rfl, FunLike.coe_sum, Finset.sum_apply,
        Finset.sum_eq_single i] at he
      · exact (lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 1 i.val (g i z)).symm.trans he
      · intro j _ hj
        exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 j.val (g j z) (fun h ↦ hj (Fin.ext h.symm))
      · simp
    · intro hz
      simp [f,hz]
  refine ⟨f,ha,?_⟩
  filter_upwards [he] with y hy
  exact not_not.symm.trans (not_congr (hy.trans (hf _).symm))

variable [PreconnectedSpace M] (h : IsAnalyticSubset E ((U : Set M)ᶜ : Set M))
  (hn : (U : Set M).Nonempty)

include h hn

theorem IsAnalyticSubset.surjective_firstHomology_map :
    Function.Surjective (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U,M))) :=
  h.isAnalyticComplement.surjective_firstHomology_map hn

theorem IsAnalyticSubset.existsUnique_extension {L : FirstHomology U →+ R}
    (hp : HasPeriodPotential L) (hd : ZeroOnPuncturedDiscs 𝓘(ℂ,E) L) :
    ∃! N : FirstHomology M →+ R, N.comp
      (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U,M))) = L :=
  h.isAnalyticComplement.existsUnique_extension hn hp hd

end ComplexGeometry
