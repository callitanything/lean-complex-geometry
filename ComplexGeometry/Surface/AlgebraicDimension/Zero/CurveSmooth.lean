module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.RootNeighbor
import ComplexGeometry.Surface.AlgebraicDimension.Zero.TorsionCover
import ComplexGeometry.Surface.AlgebraicDimension.Zero.TorsionCurve
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorFrameAlong
import ComplexGeometry.Curve.Divisor.Section.DivisorUnit
import ComplexGeometry.Curve.Sphere.SimplyConnected
import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
import ComplexGeometry.Surface.Resolution.SingularCurvePoints
import ComplexGeometry.Surface.Intersection.Curve.ZeroBettiModels
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.Surface.Classification.Table.ClassVIINumerics
import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Smooth curves on class VII surfaces with vanishing second Betti number
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere
open LineCocycle CategoryTheory

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {S : Set X} {ν : B → X}

/-- A normalization of an irreducible curve cannot have genus zero. -/
theorem IsCurveNormalization.genus_ne_zero_of_classVII
    (hν : IsCurveNormalization E S ν) (hS : IsAnalyticHypersurface E S)
    (hi : IsIrreducibleAnalyticSubset E S) (hVII : IsClassVII E X)
    (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0) :
    curveGenus B ≠ 0 := by
  intro hg
  obtain ⟨φ⟩ := (curveGenus_eq_zero_iff_sphere B).mp hg
  let : SimplyConnectedSpace RiemannSphere := RiemannSphere.simplyConnected
  let : SimplyConnectedSpace B := φ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  let : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace ℂ B
  have h3 : 0 < (3 : ℕ) := by decide
  obtain ⟨T,s,hs,hc,ho,hconn,hclass,hzero,hbetti,htriv⟩ :=
    hVII.exists_third_root_cover ha hb
  let : ConnectedSpace (T.Root s h3 hs) := hconn
  let b : B := Classical.choice inferInstance
  obtain ⟨r,hr⟩ := LineCocycle.Root.surjective_base (s := s) (hn := h3) (hs := hs) (ν b)
  obtain ⟨u,⟨hu,_,he⟩,_⟩ := existsUnique_contMDiff_lift
    (LineCocycle.Root.isCoveringMap_base (s := s) (hn := h3) (hs := hs))
    (LineCocycle.Root.isLocalDiffeomorph_base (s := s) (hn := h3) (hs := hs))
    hν.holomorphic hr
  obtain ⟨x,hx⟩ := (hS.connected_regularLocus hi).nonempty
  obtain ⟨b₀,hb₀⟩ := hν.exists_point hx.1
  have hslice : IsHolomorphicSliceAt ℂ ℂ E S (ν b₀) :=
    (hS.slice_iff_mem_regularLocus hVII.1.dimension (hν.mem b₀)).mpr (hb₀.symm ▸ hx)
  obtain ⟨U,hSU,hTU⟩ := LineCocycle.Root.exists_trivial_near_normalized_curve
    hν hu he b₀ hslice hVII.1.dimension hS hbetti
  let t := hS.reducedSection
  have htzero : t.val x = 0 := (hS.isReduced_reducedSection.eq_zero_iff x).mpr hx.1
  have ht : t ≠ 0 := by
    obtain ⟨y,hy⟩ := hS.isReduced_reducedSection.dense_nonzero.nonempty
    intro hz
    exact hy (congrFun (congrArg Subtype.val hz) y)
  have hTiU : ((T.power (-1)).restrict U).IsTrivial := by
    change ((T.power (-1)).pullback (contMDiff_subtypeVal (U := U))).IsTrivial
    rw [pullback_power]
    exact (T.restrict U).isTrivial_power hTU (-1)
  obtain ⟨eT⟩ := trivial_divisorModule_of_isTrivial_restrict
    (s := t) (K := T) (U := U)
    (fun y hy ↦ hSU ((hS.isReduced_reducedSection.eq_zero_iff y).mp hy)) hTU
  obtain ⟨eTi⟩ := trivial_divisorModule_of_isTrivial_restrict
    (s := t) (K := T.power (-1)) (U := U)
    (fun y hy ↦ hSU ((hS.isReduced_reducedSection.eq_zero_iff y).mp hy)) hTiU
  let : FiniteDimensional ℂ (moduleCohomology (divisorStructureModule t) 0) :=
    finiteDimensional_divisorModule t (LineCocycle.trivial E X) 0
  have hpos : 0 < finrank ℂ (moduleCohomology (divisorStructureModule t) 0) :=
    finrank_pos_iff.mpr (nontrivial_of_ne (divisorOne t) 0 (divisorOne_ne_zero t htzero))
  have hT : 0 < finrank ℂ (moduleCohomology (divisorModule t T) 0) := by
    rw [← (moduleCohomologyEquiv 0 eT).finrank_eq]
    exact hpos
  have hTi : 0 < finrank ℂ (moduleCohomology (divisorModule t (T.power (-1))) 0) := by
    rw [← (moduleCohomologyEquiv 0 eTi).finrank_eq]
    exact hpos
  exact LineCocycle.not_both_torsion_restrictions hVII.1.dimension hb ha
    hVII.irregularity_and_euler.2.2 ht hc ho ⟨hT,hTi⟩

/-- Every irreducible curve has smooth support and a genus-one normalization. -/
theorem IsAnalyticHypersurface.exists_smooth_genus_one_normalization_of_classVII
    (hS : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y)
      (_ : IsManifold 𝓘(ℂ) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (ν : Y → X), IsCurveNormalization E S ν ∧
      IsSmoothHypersurface ℂ E S ∧ curveGenus Y = 1 := by
  obtain ⟨Y,_,_,_,_,_,_,ν,hν,hcases⟩ :=
    hS.exists_normalization_local_models_of_bettiNumber_eq_zero hVII.1.dimension hb hi
  rcases hcases with hgood | ⟨hzero,_⟩
  · exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      ν,hν,hgood⟩
  · exact (hν.genus_ne_zero_of_classVII hS hi hVII ha hb hzero).elim

/-- Every irreducible curve is smooth. -/
theorem IsAnalyticHypersurface.smooth_of_classVII
    (hS : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) : IsSmoothHypersurface ℂ E S := by
  obtain ⟨Y,_,_,_,_,_,_,ν,hν,hs,hg⟩ :=
    hS.exists_smooth_genus_one_normalization_of_classVII hi hVII ha hb
  exact hs

end ComplexGeometry
