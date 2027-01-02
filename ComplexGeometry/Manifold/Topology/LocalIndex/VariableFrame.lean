module

import ComplexGeometry.Manifold.Topology.LocalIndex.FixedFrame
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import ComplexGeometry.Manifold.Topology.LocalIndex.DiscCount
import ComplexGeometry.Manifold.Topology.LocalIndex.FrameEstimate

/-!
# The local index is the order along the transverse slice
-/

public noncomputable section

open Filter Function Metric Module Set TauCeti Topology
namespace ComplexGeometry

namespace SurfaceIndex

open scoped ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {u : E → ℂ × ℂ} {g : ℂ → ℂ}

variable [FiniteDimensional ℂ E] {m n : ℕ}

theorem localIndex (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n)
    {A : E → (ℂ × ℂ →L[ℂ] E)} (hc : ContinuousAt A x) (hA : Bijective (A x))
    (hu : AnalyticAt ℂ u x) (hu₀ : u x = 0) (hd : Bijective (fderiv ℂ u x))
    (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0) (hm : analyticOrderAt g 0 = (m : ℕ∞))
    {f : C(E, E)} (hf : ⇑f =ᶠ[𝓝 x] fun t ↦ A t (g (u t).1, (u t).2)) :
    o.localIndex o f x = m := by
  let P (t : E) := (g (u t).1, (u t).2)
  have hg' : AnalyticAt ℂ g (u x).1 := by rwa [hu₀]
  have h₁ := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (u x)).comp hu
  have h₂ := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (u x)).comp hu
  change AnalyticAt ℂ g (((ContinuousLinearMap.fst ℂ ℂ ℂ) ∘ u) x) at hg'
  have hp : AnalyticAt ℂ P x := (hg'.comp h₁).prod h₂
  have hh := ((A x).analyticAt (P x)).comp hp
  obtain ⟨r, hr, ha⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hh.eventually_analyticAt
  have hcont : ContinuousOn (A x ∘ P) (closedBall x r) :=
    fun _ ht ↦ (ha ht).continuousAt.continuousWithinAt
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq Metric.isClosed_closedBall
    ⟨_, hcont.domRestrict⟩
  have hFP : ⇑F =ᶠ[𝓝 x] (A x ∘ P) :=
    eventually_of_mem (closedBall_mem_nhds _ hr) fun t ht ↦ congrArg (· ⟨t, ht⟩) hF
  have hzero : F x = 0 := by
    rw [hFP.eq_of_nhds, comp_apply]
    have h : P x = 0 := by ext <;> simp [P, hu₀, hg₀]
    rw [h, map_zero]
  have hind := localIndex_fixed o hE hA.1 hu hu₀ hd hg hg₀ hm hFP
  refine Eq.trans (o.localIndex_eq_of_norm_sub_lt o hE (f := F) (g := f) (x := x) ?_).symm hind
  obtain ⟨R, hR, hi, -⟩ := exists_disc_count hg hg₀ hm
  obtain ⟨U, hU, hj, -⟩ := exists_coordinate_neighborhood hu hu₀ hd
  have hfst : ∀ᶠ t in 𝓝 x, (u t).1 ∈ ball 0 R :=
    hu.continuousAt.fst.eventually (by simp only [hu₀]; exact ball_mem_nhds (0 : ℂ) hR)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hf, hFP, hfst, hU, eventually_sub_lt hc hA] with t ht ht' hs htU htn htx
  rw [hzero, sub_zero, ht, ht']
  apply htn (P t)
  intro h
  have h₂ : (u t).2 = 0 := congrArg Prod.snd h
  have h₁ : (u t).1 = 0 := hi _ hs (congrArg Prod.fst h)
  exact htx (hj htU (mem_of_mem_nhds hU) ((Prod.ext h₁ h₂).trans hu₀.symm))

end SurfaceIndex
end ComplexGeometry
