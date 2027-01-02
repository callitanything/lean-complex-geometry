module

import ComplexGeometry.Surface.Intersection.Curvature.Representatives
public import ComplexGeometry.LineBundle.Curvature.Unit
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions

/-!
# Nonvanishing loci of sections of orthogonal divisors
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Bundle TauCeti ComplexGeometry Module
open scoped ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.Singular
namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} {ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [ConnectedSpace X] (h : finrank ℂ E = 2) (L : LineCocycle E X ι)
attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 320
set_option synthInstance.maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false

open scoped Bundle
variable {κ : Type*} (K : LineCocycle E X κ)

open Filter TopologicalSpace Set
open scoped Topology
namespace Curvature
local notation "R" => 𝓘(ℝ,E)
local notation "D" => 𝓘(ℝ,ℂ)

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] in
theorem smooth_unit_locus (s : X → ℂ)
    (hs : ∀ x, ContMDiffAt R D ∞ (L.coeff s (L.indexAt x)) x) :
    IsOpen {x | s x ≠ 0} ∧ IsUnitOn L {x | s x ≠ 0} s := by
  have sm (i x) (hi : x ∈ L.domain i) : ContMDiffAt R D ∞ (L.coeff s i) x := by
    apply ((contMDiffAt_real (factor_smooth L (L.mem_domain x) hi)).mul
      (hs x)).congr_of_eventuallyEq
    filter_upwards [(L.domain (L.indexAt x)).isOpen.eventually_mem (L.mem_domain x),
      (L.domain i).isOpen.eventually_mem hi] with y hy hy'
    exact L.coeff_change s hy hy'
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun y hy ↦ hy,fun i x _ hi ↦ sm i x hi⟩
  intro x hx
  have hn : L.coeff s (L.indexAt x) x ≠ 0 := by rw [L.coeff_indexAt]; exact hx
  filter_upwards [(hs x).continuousAt.eventually_ne hn,
    (L.domain (L.indexAt x)).isOpen.eventually_mem (L.mem_domain x)] with y hy hy'
  exact mt (L.coeff_eq_zero_iff s hy').mpr hy

include h in
theorem covered_of_orthogonal (h₀ : L.intersectionNumber h K = 0) :
    ∃ (U V : Set X) (s t : X → ℂ), IsOpen U ∧ IsOpen V ∧
      (∀ x, x ∈ U ∨ x ∈ V) ∧ IsUnitOn L U s ∧ IsUnitOn K V t := by
  obtain ⟨σ,hσ⟩ := smooth_orthogonal_pair h L K h₀
  let s : X → ℂ := fun x ↦ (σ x).1
  let t : X → ℂ := fun x ↦ (σ x).2
  have hst (x : X) : ContMDiffAt R 𝓘(ℝ,ℂ × ℂ) ∞
      (fun y ↦ (L.coeff s (L.indexAt x) y,K.coeff t (K.indexAt x) y)) x :=
    (contMDiffAt_section_iff x).mp (σ.contMDiff x)
  obtain ⟨hu,h₁⟩ := smooth_unit_locus L s
    (fun x ↦ (ContinuousLinearMap.fst ℝ ℂ ℂ).contMDiffAt.comp x (hst x))
  obtain ⟨hv,h₂⟩ := smooth_unit_locus K t
    (fun x ↦ (ContinuousLinearMap.snd ℝ ℂ ℂ).contMDiffAt.comp x (hst x))
  refine ⟨_,_,s,t,hu,hv,?_,h₁,h₂⟩
  intro x
  change s x ≠ 0 ∨ t x ≠ 0
  by_contra! h'
  exact hσ x (Prod.ext h'.1 h'.2)

end Curvature
end ComplexGeometry.SurfaceAnalysis
