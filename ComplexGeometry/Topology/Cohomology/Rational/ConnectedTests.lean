module

public import ComplexGeometry.Topology.Homology.DegreeOne.LoopGenerators
public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap

/-!
# Testing rational periods on connected spaces
-/

public section

open Filter Function Set
open unitInterval
open scoped Topology

namespace ComplexGeometry

open Singular

variable {X : Type} [TopologicalSpace X]

/-- No connectedness assumption on the target space is needed if all base points
are used. -/
theorem FirstHomology.ext_on_loops {A : Type*} [AddCommGroup A] {f g : FirstHomology X →+ A}
    (h : ∀ (x : X) (a : FundamentalGroup X x),
      f (hurewicz x a).toAdd = g (hurewicz x a).toAdd) : f = g := by
  let e := firstHomologyEquivCycles X
  let j : FirstHomology X →+ EdgeQuotient X := (Cycles X).subtype.comp e.toAddMonoidHom
  let S : AddSubgroup (EdgeQuotient X) := (f - g).ker.map j
  have hloops (x : X) (p : Path x x) : edge p.toContinuousMap ∈ S := by
    let a : FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
    refine ⟨(hurewicz x a).toAdd, ?_, ?_⟩
    · change f (hurewicz x a).toAdd - g (hurewicz x a).toAdd = 0
      exact sub_eq_zero.mpr (h x a)
    · change (e (hurewicz x a).toAdd).val = edge p.toContinuousMap
      rw [hurewicz_edge]
      rfl
  have hall := cycles_le_of_loop_edges S hloops
  apply AddMonoidHom.ext
  intro a
  have ha : j a ∈ S := hall (e a).property
  obtain ⟨b, hb, hab⟩ := ha
  have heq : b = a := by
    apply e.injective
    apply Subtype.ext
    exact hab
  subst b
  change f a - g a = 0 at hb
  exact sub_eq_zero.mp hb

/-- One may test a functional on degree-one homology using connected spaces. -/
theorem RationalHomology.ext_on_connected {V : Type*} [AddCommGroup V] [Module ℚ V]
    {f g : RationalHomology X 1 →ₗ[ℚ] V}
    (h : ∀ {K : Type} [TopologicalSpace K] [ConnectedSpace K] (u : C(K, X)),
      f.comp (RationalHomology.map u 1) = g.comp (RationalHomology.map u 1)) : f = g := by
  apply RationalHomology.ext_on_integral
  have heq : f.toAddMonoidHom.comp (IntegralHomology.toRational X 1).toAddMonoidHom =
      g.toAddMonoidHom.comp (IntegralHomology.toRational X 1).toAddMonoidHom := by
    apply FirstHomology.ext_on_loops
    intro x a
    obtain ⟨p, hp⟩ := Quotient.mk_surjective a.toPath
    have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = a :=
      congrArg FundamentalGroup.fromPath hp
    subst a
    let K : Set X := Set.range p
    let y : K := ⟨x, ⟨0, p.source⟩⟩
    let : ConnectedSpace K := isConnected_iff_connectedSpace.mp (isConnected_range p.continuous)
    let j : C(K, X) := ContinuousMap.subtypeVal K
    let q : Path y y := {
      toFun := fun t ↦ ⟨p t, ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
    let b : FundamentalGroup K y := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)
    have hb : FundamentalGroup.map j y b = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
      rfl
    have hh := congrArg (fun F : RationalHomology K 1 →ₗ[ℚ] V ↦
      F (IntegralHomology.toRational K 1 (hurewicz y b).toAdd)) (h j)
    simp only [LinearMap.comp_apply, ← IntegralHomology.toRational_map,
      IntegralHomology.map_one, hurewicz_map, hb] at hh
    exact hh
  intro z
  exact congrArg (fun F : FirstHomology X →+ V ↦ F z) heq

end ComplexGeometry
