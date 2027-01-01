module

public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfaceEquation
public import ComplexGeometry.LineBundle.Section.AssociatedSections
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Defining sections of smooth hypersurfaces

A defining section cuts out the specified subset and is transverse
to the zero section. It determines its line up to unique isomorphism
of pairs.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {S : Set M} {L : LineCocycle E M ι}
  {A : LineCocycle E M κ} {s : L.sections} {t : A.sections}

/-- A holomorphic section with simple zeros precisely on a given subset. -/
structure IsDefiningSection (s : L.sections) (S : Set M) : Prop where
  /-- The zero set of the section is the specified subset. -/
  zero_iff : ∀ x, s.val x = 0 ↔ x ∈ S
  /-- The derivative is surjective at each zero. -/
  transverse : IsTransverseSection s

namespace IsDefiningSection

variable (hs : IsDefiningSection s S)

include hs

theorem equation {j : ι} {x : M} (hx : x ∈ L.domain j) :
    IsRegularEquationAt E S (L.coeff s.val j) x := by
  refine ⟨(L.mem_sections_iff.mp s.property _ x hx).contMDiffAt
    ((L.domain j).isOpen.mem_nhds hx),?_,?_⟩
  · filter_upwards [(L.domain j).isOpen.mem_nhds hx] with y hy
    exact (L.coeff_eq_zero_iff s.val hy).trans (hs.zero_iff y)
  · intro h
    have hz := (L.coeff_eq_zero_iff s.val hx).mp h
    exact (surjective_sectionDifferential_iff s hz hx).mp (hs.transverse x hz)

/-- The complement of the zero set is dense. -/
theorem dense_ne_zero : Dense {x | s.val x ≠ 0} := by
  intro x
  apply mem_closure_iff_frequently.mpr
  apply ((hs.equation (L.mem_domain x)).frequently_ne_zero.and_eventually
    ((L.domain _).isOpen.mem_nhds (L.mem_domain x))).mono
  intro y hy
  exact mt (L.coeff_eq_zero_iff s.val hy.2).mpr hy.1

theorem iso_eq {e d : L.Iso A} (h : e.sectionsEquiv s = d.sectionsEquiv s) : e = d := by
  have hh : e.hom = d.hom := by
    apply eq_of_dense hs.dense_ne_zero
    intro x hx
    apply mul_right_cancel₀ hx
    exact congrArg (fun u : A.sections ↦ u.val x) h
  cases e
  cases d
  congr

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)

include e in
theorem isSmoothHypersurface : IsSmoothHypersurface F E S :=
  (isSmoothHypersurface_iff_local_equations e).mpr fun x ↦ ⟨_,hs.equation (L.mem_domain x)⟩

/-- Two transverse defining sections of the same subset determine a unique isomorphism
of their lines carrying one section to the other. -/
theorem existsUnique_iso (ht : IsDefiningSection t S) :
    ∃! d : L.Iso A, d.sectionsEquiv s = t := by
  have h : ∀ x, ∃ i j, x ∈ L.domain i ∧ x ∈ A.domain j ∧
      LocallyAssociatedAt E (L.coeff s.val i) (A.coeff t.val j) x := fun x ↦
    ⟨_,_,L.mem_domain x,A.mem_domain x,(hs.equation (L.mem_domain x)).associated
      (ht.equation (A.mem_domain x))⟩
  obtain ⟨d,hd⟩ := exists_iso_of_associated hs.dense_ne_zero h
  exact ⟨d,hd,fun _ hu ↦ hs.iso_eq (hu.trans hd.symm)⟩

end IsDefiningSection

end ComplexGeometry.LineCocycle
