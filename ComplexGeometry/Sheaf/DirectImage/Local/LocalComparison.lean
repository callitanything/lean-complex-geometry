module

public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Local comparison of holomorphic modules

A compatible family of linear maps is an isomorphism if it is
bijective over arbitrarily small opens around each point.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N P : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (f : ∀ U : Opens X, onOpen N U →ₗ[HolomorphicFunction E U] onOpen P U)
  (hnat : ∀ ⦃U V : Opens X⦄ (i : V ≤ U) (s : onOpen N U),
    restrict P i (f U s) = f V (restrict N i s))
  (h : ∀ (U : Opens X) (x : X), x ∈ U →
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ Bijective (f V))

include hnat h in
theorem bijective_onOpen_of_basis (U : Opens X) : Bijective (f U) := by
  classical
  have hinj (W : Opens X) : Injective (f W) := by
    intro s t he
    have hlocal (x : W) : ∃ V : Opens X, x.val ∈ V ∧ V ≤ W ∧ Injective (f V) := by
      obtain ⟨V, hx, hVW, hV⟩ := h W x.val x.property
      exact ⟨V, hx, hVW, hV.injective⟩
    choose V hx hVW hV using hlocal
    have hc : W ≤ iSup V := by
      intro x hxW
      exact Opens.mem_iSup.mpr ⟨⟨x, hxW⟩, hx ⟨x, hxW⟩⟩
    apply eq_of_locally_eq N V hVW hc
    intro x
    apply hV x
    rw [← hnat, ← hnat, he]
  refine ⟨hinj U, ?_⟩
  intro s
  have hlocal (x : U) : ∃ (V : Opens X) (_ : x.val ∈ V) (hVU : V ≤ U)
      (t : onOpen N V), f V t = restrict P hVU s := by
    obtain ⟨V, hx, hVU, hV⟩ := h U x.val x.property
    obtain ⟨t, ht⟩ := hV.surjective (restrict P hVU s)
    exact ⟨V, hx, hVU, t, ht⟩
  choose V hx hVU t ht using hlocal
  have hc : U ≤ iSup V := by
    intro x hxU
    exact Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx ⟨x, hxU⟩⟩
  have hcompat (x y : U) :
      restrict N (inf_le_left : V x ⊓ V y ≤ V x) (t x) =
      restrict N (inf_le_right : V x ⊓ V y ≤ V y) (t y) := by
    apply hinj (V x ⊓ V y)
    rw [← hnat, ← hnat, ht x, ht y]
    simp only [restrict_restrict]
  obtain ⟨z, hz, _⟩ := existsUnique_gluing N V hVU hc t hcompat
  refine ⟨z, ?_⟩
  apply eq_of_locally_eq P V hVU hc
  intro x
  rw [hnat, hz x, ht x]

def isoOfBasis
    (f : ∀ U : Opens X, onOpen N U →ₗ[HolomorphicFunction E U] onOpen P U)
    (hnat : ∀ ⦃U V : Opens X⦄ (i : V ≤ U) (s : onOpen N U),
      restrict P i (f U s) = f V (restrict N i s))
    (h : ∀ (U : Opens X) (x : X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ Bijective (f V)) : N ≅ P := by
  exact (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun U ↦ (LinearEquiv.ofBijective (f (unop U))
        (bijective_onOpen_of_basis f hnat h (unop U))).toModuleIso) (by
          intro U V i
          ext s
          exact (hnat (leOfHom i.unop) s).symm))

theorem isoOfBasis_hom_apply (U : Opens X) (s : onOpen N U) :
    (show onOpen P U from (isoOfBasis f hnat h).hom.val.app (op U) s) = f U s := by
  change (((SheafOfModules.forget _).map (isoOfBasis f hnat h).hom).app (op U) s) = _
  simp only [isoOfBasis, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

end ComplexGeometry.HolomorphicModule
