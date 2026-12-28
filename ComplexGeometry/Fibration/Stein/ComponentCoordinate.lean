module

public import ComplexGeometry.Fibration.Stein.CentralDiscPart
public import ComplexGeometry.AnalyticSet.Complement.AnalyticSetPaths
public import ComplexGeometry.Fibration.Curve.CurveOpenMap
public import ComplexGeometry.Fibration.RegularValue.IsolatedCriticalDisc
public import ComplexGeometry.Topology.Map.Components.ProperFibreComponent
public import ComplexGeometry.Topology.Map.Components.RecognizeFibreComponents
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Coordinates separating the components of each fibre near a given component
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace FibreComponentSpace

open Topology Metric

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (ho : IsOpenMap p)

include hp in
theorem locallyConnectedSpace_fibre (b : B) : LocallyConnectedSpace ↥(p ⁻¹' {b}) := by
  have := locallyPathConnectedSpace_fibre_curve hp b
  infer_instance

include hp hpr ho in
/-- The root on the isolated part is constant precisely on the fibres
of the projection to the component space. Its image is the unit disc. -/
theorem exists_component_coordinate [T2Space X] (x : X) :
    ∃ U : Opens X, x ∈ U ∧ project p ⁻¹' (project p '' (U : Set X)) = (U : Set X) ∧
      ∃ F : U → ℂ, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F ∧ IsOpenMap F ∧
        range F = ball (0 : ℂ) 1 ∧ ∀ u v : U, project p u.val = project p v.val ↔ F u = F v := by
  have := locallyConnectedSpace_fibre hp (p x)
  obtain ⟨D,hD,hpart⟩ := exists_clopen_part_of_fibre hpr x isOpen_univ (subset_univ _)
  obtain ⟨W,hxW,hW,_,hd⟩ := exists_disc_off_criticalValues hp hpr (p x) hD
  obtain ⟨V,hxV,hV,hcon,t,ht0,ht,hi,hr⟩ :=
    exists_unit_disc_coordinate (W.isOpen.mem_nhds hxW)
  obtain ⟨U,hx,_,hs,hc,he⟩ := hpart V hxV (hV.trans hW)
  have hsa := saturated_clopen_part hpr.continuous hs hc
  obtain ⟨n,F,hn,hF,hpow,hrF,hcF⟩ := exists_root_on_part hp hs ht hpr ho hx hc he
    (fun y hy ↦ hd y (hV hy)) ht0 hi hr
  refine ⟨U,hx,hsa,F,hF,?_,hrF,project_eq_iff_of_finite_image hsa hF.continuous hcF ?_ ?_⟩
  · have := (connected_clopen_part hs hx hpr ho hc he).1
    obtain ⟨u,hu⟩ := UpperDisc.nonempty_tube hF hrF
    obtain ⟨v,hv⟩ := (show (0 : ℂ) ∈ range F by simp [hrF])
    refine isOpenMap_of_nonconstant_to_curve hF ⟨u,v,?_⟩
    rw [hv]
    exact (UpperDisc.mem_tube_iff_ne_zero hF hrF _).mp hu
  · intro u v h
    let q : U → V := MapsTo.restrict p U V (show MapsTo p U V from hs)
    have hq : q u = q v := hi.injective (by
      change t (p u.val) = t (p v.val)
      rw [← hpow,← hpow,h])
    exact congrArg Subtype.val hq
  · intro u
    refine (Polynomial.nthRootsFinset n (t (p u.val))).finite_toSet.subset ?_
    rintro _ ⟨v,(h : p v.val = p u.val),rfl⟩
    exact (Polynomial.mem_nthRootsFinset hn _).mpr ((hpow v).trans (congrArg t h))

end FibreComponentSpace

end ComplexGeometry
