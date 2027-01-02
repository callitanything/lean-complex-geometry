module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.RootComponents
import ComplexGeometry.LineBundle.Root.Lift
import ComplexGeometry.Manifold.Covering.Lift.CompactLocalInverse
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.Root

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X]
  {ι : Type*} {T : LineCocycle E X ι} {n : ℕ} {s : (T.power n).sections}
  {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [ConnectedSpace (T.Root s hn hs)]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {S : Set X} {ν : B → X} (hν : IsCurveNormalization E S ν)
  {u : B → T.Root s hn hs} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ u)
  (he : base ∘ u = ν) (b : B) (hb : IsHolomorphicSliceAt ℂ ℂ E S (ν b))
  (d : finrank ℂ E = 2) (hS : IsAnalyticHypersurface E S)
  (hbetti : bettiNumber (T.Root s hn hs) 2 = 0)

include hν hu he hb d hS hbetti in
/-- The original line is trivial on a neighborhood of the lifted curve. -/
theorem exists_trivial_near_normalized_curve :
    ∃ U : Opens X, S ⊆ U ∧ (T.restrict U).IsTrivial := by
  have hk : IsCompact (range u) := isCompact_range hu.continuous
  have hi := injOn_base_range_of_bettiNumber_eq_zero hν hu he b hb d hS hbetti
  obtain ⟨D,hD,hp⟩ := exists_partialDiffeomorph_of_compact hk hi
    (fun z _ ↦ (isLocalDiffeomorph_base (s := s) (hn := hn) (hs := hs)) z)
  let U : Opens X := ⟨D.target,D.open_target⟩
  have hSU : S ⊆ U := by
    intro x hx
    obtain ⟨c,hc⟩ := hν.exists_point hx
    change x ∈ D.target
    have hm : base (u c) ∈ D.target :=
      (congrArg (fun z ↦ z ∈ D.target) (congrFun hp (u c))).mp
        (D.map_source (hD (mem_range_self c)))
    have huc : (u c).base = x := (congrFun he c).trans hc
    exact huc ▸ hm
  let v : U → T.Root s hn hs := fun x ↦ D.symm x
  have hv : Continuous v := D.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtypeVal
    (fun x ↦ x.property)
  have hvbase : base ∘ v = (Subtype.val : U → X) := by
    funext x
    exact (congrFun hp (D.symm x)).symm.trans (D.right_inv x.property)
  exact ⟨U,hSU,isTrivial_pullback_of_lift (contMDiff_subtypeVal (U := U)) v hv hvbase⟩

end ComplexGeometry.LineCocycle.Root
