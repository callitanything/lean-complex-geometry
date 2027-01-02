module

public import ComplexGeometry.Surface.Period.Potential.ClosedCurvature
public import ComplexGeometry.Surface.Period.Potential.CochainDerivative
public import ComplexGeometry.Surface.Period.Potential.RealDC
public import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
public import Mathlib.Tactic.ENatToNat
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import ComplexGeometry.Surface.Period.Potential.SmoothExtension

/-!
# Vanishing curvature and local holomorphic potentials
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}
local notation "C" => 𝓘(ℝ,ℂ)
variable [T2Space M]

theorem local_exact {η : SmoothForm J M ℝ 1} {x : M}
    (h : ∀ᶠ y in 𝓝 x, mextDeriv η.val y = 0) :
    ∃ r : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ r ∧
      ∀ᶠ y in 𝓝 x, ∀ v : E, η.val y ![v] = derivReal E r y v := by
  obtain ⟨V,hV,ψ,hψ,hp⟩ := exists_mextDeriv_eq_nhds
    (k:=0) (r:=⊤) (by simp) η.isSmoothForm h
  let f : SmoothForm J M ℝ 0 := ⟨ψ,hψ.mem_smoothBundleForms⟩
  refine ⟨_,f.contMDiff_apply_zero,?_⟩
  filter_upwards [hV] with y hy v
  rw [← hp y hy]
  have hf : ψ = RoughForm.ofFunction J (fun u ↦ f.val u 0) := by
    funext u
    ext p
    rw [RoughForm.ofFunction_apply,Subsingleton.elim p 0]
  rw [hf,mextDeriv_ofFunction_apply]
  rfl

theorem local_potential_of_ddbar {s : ImSplit z} {t : ImSplit w}
    {β γ : RoughForm J M ℝ 2} (hU : iSup U = ⊤) (hs : Attached s β) (ht : Attached t γ)
    {a b : ℝ} {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ) ∞ u)
    (he : a • β + b • γ + (2 : ℝ) • ddbarForm E u = 0) :
    LocalPotential s t a b := by
  obtain ⟨δ,hδ,hd⟩ := exists_real_dC hu
  refine ⟨u,hu,?_⟩
  intro x
  obtain ⟨i,hi⟩ : ∃ i, x ∈ U i := Opens.mem_iSup.mp (by rw [hU]; trivial)
  obtain ⟨η,hη⟩ := hs.local_form hi
  obtain ⟨ξ,hξ⟩ := ht.local_form hi
  let ρ := a • η + b • ξ + δ
  have hc : ∀ᶠ y in 𝓝 x, mextDeriv ρ.val y = 0 := by
    filter_upwards [hη,hξ] with y h1 h2
    rw [← mextDerivₗ_apply]
    unfold ρ
    rw [map_add,map_add,map_smul,map_smul]
    change a • (mextDerivₗ J 1 η).val y + b • (mextDerivₗ J 1 ξ).val y +
      (mextDerivₗ J 1 δ).val y = 0
    rw [mextDerivₗ_apply,mextDerivₗ_apply,mextDerivₗ_apply,h1.2,h2.2,hd]
    exact congrFun he y
  obtain ⟨g,hg,hp⟩ := local_exact (η:=ρ) hc
  refine ⟨i,hi,-g,?_⟩
  filter_upwards [hp,hη,hξ] with y hy h1 h2
  refine ⟨hg.neg y,fun v ↦ ?_⟩
  have hu' := hy v
  change a * η.val y ![v] + b * ξ.val y ![v] + δ.val y ![v] = _ at hu'
  rw [h1.1,h2.1,hδ] at hu'
  change a * defect E (s.f i) y v + b * defect E (t.f i) y v = _
  have hn : derivReal E (-g) y v = -derivReal E g y v := by
    exact DFunLike.congr_fun (mvfderiv_neg (I:=J) (g:=g) (x:=y)) v
  rw [hn]
  linarith

end ComplexGeometry.SurfaceAnalysis.Potentials
