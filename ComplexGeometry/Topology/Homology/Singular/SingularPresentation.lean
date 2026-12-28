module

public import ComplexGeometry.Topology.Homology.Singular.SingularCoordinates

/-!
# Comparing the endpoint and triangle presentation with singular chains
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial Function unitInterval

namespace ComplexGeometry.Singular

universe u

variable {X : Type u} [TopologicalSpace X]

theorem chain_hom_ext {n : ℕ} {A : Type*} [AddCommGroup A]
    {f g : (chains X).X n →+ A}
    (h : ∀ s : (singularSet X) _⦋n⦌,
      f (simplexGenerator.{u, 0} (singularSet X) s) =
      g (simplexGenerator.{u, 0} (singularSet X) s)) : f = g := by
  obtain ⟨e, he⟩ := exists_chain_equiv.{u, 0} (singularSet X) n
  have heq : f.comp e.toAddMonoidHom = g.comp e.toAddMonoidHom := by
    apply FreeAddCommGroup.lift_ext
    intro x
    change f (e (FreeAddCommGroup.of x)) = g (e (FreeAddCommGroup.of x))
    rw [he, h]
  apply AddMonoidHom.ext
  intro x
  obtain ⟨v, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun heq v

def project (X : Type u) [TopologicalSpace X] : (chains X).X 1 →+ EdgeQuotient X :=
  (QuotientAddGroup.mk' (boundaries X)).comp (coordinates (edgeEquiv X)).toAddMonoidHom

theorem project_surjective (X : Type u) [TopologicalSpace X] : Surjective (project X) := by
  intro a
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨u, rfl⟩ := (coordinates (edgeEquiv X)).surjective v
  exact ⟨u, rfl⟩

theorem project_generator (s : (singularSet X) _⦋1⦌) :
    project X (simplexGenerator.{u, 0} (singularSet X) s) = edge (edgeEquiv X s) := by
  change QuotientAddGroup.mk' _ (coordinates _ _) = _
  rw [coordinates_generator]
  rfl

theorem boundary_project (x : (chains X).X 1) :
    boundary X (project X x) = coordinates (vertexEquiv X) (((chains X).d 1 0) x) := by
  have h : (boundary X).comp (project X) =
      (coordinates (vertexEquiv X)).toAddMonoidHom.comp
        ((chains X).d 1 0).hom.toAddMonoidHom := by
    apply chain_hom_ext
    intro s
    rw [AddMonoidHom.comp_apply, project_generator, boundary_edge]
    exact (simplexGenerator_one_boundary s).symm
  exact DFunLike.congr_fun h x

theorem project_eq_zero_iff (x : (chains X).X 1) :
    project X x = 0 ↔ ∃ y, ((chains X).d 2 1) y = x := by
  constructor
  · intro hx
    let e := coordinates (edgeEquiv X)
    let f := e.toAddMonoidHom.comp ((chains X).d 2 1).hom.toAddMonoidHom
    have hsub : boundaries X ≤ f.range := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨s, rfl⟩
      obtain ⟨t, rfl⟩ := (triangleEquiv X).surjective s
      exact ⟨simplexGenerator.{u, 0} (singularSet X) t, simplexGenerator_two_boundary t⟩
    have hm : e x ∈ boundaries X := (QuotientAddGroup.eq_zero_iff _).mp hx
    obtain ⟨v, hv⟩ := hsub hm
    exact ⟨v, e.injective hv⟩
  · rintro ⟨y, rfl⟩
    have h : (project X).comp ((chains X).d 2 1).hom.toAddMonoidHom = 0 := by
      apply chain_hom_ext
      intro s
      change QuotientAddGroup.mk' (boundaries X)
        (coordinates (edgeEquiv X) (((chains X).d 2 1)
          (simplexGenerator.{u, 0} (singularSet X) s))) = 0
      rw [simplexGenerator_two_boundary]
      exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨_, rfl⟩)
    exact DFunLike.congr_fun h y

end ComplexGeometry.Singular
