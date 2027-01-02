module

import ComplexGeometry.Surface.Divisor.Component.SeparatedDivisor
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Divisor.Degree.CompactProperIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ComponentKernel

/-!
# Removing the exact multiple of the primitive divisor from a vertical section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  [Fintype ↥(divisorComponents s)] (hc : IsConnected {x | s.val x = 0})
  (h₀ : ∀ i, (D.componentDivisor i).degree d L = 0)

omit [Fintype ↥(divisorComponents s)] in
theorem component_degree_of_disjoint (h : ∀ x, s.val x = 0 → a.val x ≠ 0)
    (i : ↥(divisorComponents s)) : (D.componentDivisor i).degree d K = 0 := by
  have he : commonZeros (D.component i).reducedSection a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun x hx ↦ h x (component_zero i
      (((D.component i).isReduced_reducedSection.eq_zero_iff x).mp hx.1)) hx.2
  exact ((D.componentDivisor i).degree_eq_zero_iff d (he ▸ finite_empty)).mpr he

include hc h₀ in
theorem exists_factor_primitive_pow (A : IsCompactDivisor a) (hT : IsClosed T)
    (hd : Disjoint {x | s.val x = 0} T) (h : {x | a.val x = 0} ⊆ {x | s.val x = 0} ∪ T)
    (hk : ∀ i, (D.componentDivisor i).degree d K = 0) :
    ∃ (n : ℕ) (f : (D.primitiveLine.power n).Hom K),
      f.mapSections (D.primitiveLine.powSection D.primitiveSection n) = a ∧
      {x | f.val x = 0} ⊆ T := by
  obtain ⟨μ,J,t,g,hg,ht,hr⟩ := A.exists_factor_of_separation D.compact.isClosed hT hd h
  have hj (i : ↥(divisorComponents s)) : (D.componentDivisor i).degree d J = 0 := by
    have he := D.component_degree_of_disjoint d (a := g)
      (fun x hx hz ↦ Set.disjoint_left.mp hd hx (hr hz)) i
    rw [degree_homLine,hk,zero_sub,neg_eq_zero] at he
    exact he
  obtain ⟨e,he⟩ := D.exists_iso_primitive_pow_of_degree_zero d hc h₀ ht hj
  let n := Finset.univ.gcd fun j ↦ D.weightOn j t
  refine ⟨n,g.comp e.symm.hom,?_,?_⟩
  · dsimp only [n]
    rw [← he,← hg]
    apply Subtype.ext
    funext x
    simp only [Hom.mapSections_apply,Hom.comp_apply,Iso.sectionsEquiv_apply,Iso.symm_hom_apply]
    have hn := e.ne_zero x
    field_simp
  intro x hx
  change (g.comp e.symm.hom).val x = 0 at hx
  rw [Hom.comp_apply] at hx
  exact hr ((mul_eq_zero.mp hx).resolve_right (e.symm.ne_zero _))

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
