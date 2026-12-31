module

public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Product charts from compact parametrizations
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  {p : C(X, B)} {U : Set B}

/-- A continuous family of bijective parametrizations by a compact fiber
has a continuous inverse. Projection from the product is proper. -/
theorem nonempty_fiberProductChart_of_bijOn [T2Space X] [CompactSpace F]
    {e : ↥U → F → X} (he : Continuous (uncurry e))
    (hr : ∀ u, BijOn (e u) univ (p ⁻¹' {u.val})) : Nonempty (FiberProductChart p U F) := by
  have hproj (u : U) (w : F) : p (e u w) = u.val := (hr u).1 (mem_univ w)
  let f : U × F → ↥(p ⁻¹' U) := fun q ↦ ⟨e q.1 q.2, by
    change p (e q.1 q.2) ∈ U
    rw [hproj]
    exact q.1.property⟩
  let g : ↥(p ⁻¹' U) → U := fun x ↦ ⟨p x.val, x.property⟩
  have hf : Continuous f := he.subtype_mk _
  have hg : Continuous g := (p.continuous.comp continuous_subtypeVal).subtype_mk _
  have hcomp : g ∘ f = Prod.fst := by
    funext q
    apply Subtype.ext
    exact hproj q.1 q.2
  have hproper : IsProperMap f := isProperMap_of_comp_of_t2 hf hg (by
    rw [hcomp]
    exact isProperMap_fst_of_compactSpace)
  have hinj : Injective f := by
    rintro ⟨u,a⟩ ⟨v,b⟩ hab
    have huv : u = v := by
      apply Subtype.ext
      exact (hproj u a).symm.trans ((congrArg (fun x ↦ p x.val) hab).trans (hproj v b))
    subst v
    have hab' : e u a = e u b := congrArg Subtype.val hab
    have heq : a = b := (hr u).2.1 (mem_univ a) (mem_univ b) hab'
    rw [heq]
  have hsurj : Surjective f := by
    intro x
    let u : U := ⟨p x.val, x.property⟩
    obtain ⟨w, hw, heq⟩ := (hr u).2.2 (show x.val ∈ p ⁻¹' {u.val} from rfl)
    exact ⟨(u,w), Subtype.ext heq⟩
  let H : U × F ≃ₜ ↥(p ⁻¹' U) :=
    ((isHomeomorph_iff_continuous_isClosedMap_bijective).mpr ⟨hf, hproper.isClosedMap, hinj, hsurj⟩).homeomorph f
  refine ⟨⟨H.symm, ?_⟩⟩
  intro x
  have hh : f (H.symm x) = x := H.apply_symm_apply x
  have hbase := congrArg g hh
  change (H.symm x).1.val = p x.val
  have hh' : g (f (H.symm x)) = (H.symm x).1 := congrFun hcomp (H.symm x)
  exact congrArg Subtype.val (hh'.symm.trans hbase)

end ComplexGeometry
