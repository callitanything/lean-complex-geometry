module

public import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberGerm
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# The stalk of a finite direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Oka.Transfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M N : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] {p : M → N}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))
  {x : M} {y : N} {U : Opens N}

variable (hc : IsClosedMap p)

include hc in
private theorem small_fiberTube {D : Opens M} (hD : ∀ x : ↥(p ⁻¹' {y}), x.val ∈ D) :
    ∃ V : Opens N, y ∈ V ∧ fiberTube hp.continuous V ≤ D := by
  refine ⟨⟨(p '' (D : Set M)ᶜ)ᶜ,(hc _ D.isOpen.isClosed_compl).isOpen_compl⟩,?_,?_⟩
  · rintro ⟨z,hz,h⟩
    exact hz (hD ⟨z,h⟩)
  · intro z hz
    by_contra hn
    exact hz ⟨z,hn,rfl⟩

include hc in
theorem injective_directStalkMap (y : N) : Injective (directStalkMap hp A y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨D,_,hd,s,rfl⟩ := exists_moduleGerm v (show y ∈ (⊤ : Opens N) from trivial)
  let t : A.val.obj (op (fiberTube hp.continuous D)) := s
  have hx (x : ↥(p ⁻¹' {y})) : x.val ∈ fiberTube hp.continuous D :=
    show p x.val ∈ D from (show p x.val = y from x.property).symm ▸ hd
  have hz (x : ↥(p ⁻¹' {y})) : moduleGerm A (hx x) t = 0 :=
    (directStalkComponent_germ hp A (show p x.val = y from x.property) hd t).symm.trans
      (congrFun hv x)
  choose W hw i he using fun x ↦ moduleGerm_eq_zero (hz x)
  obtain ⟨V,hv,hV⟩ := small_fiberTube hp hc (D := ⨆ x, W x) (fun x ↦ (le_iSup W x) (hw x))
  have k : V ⊓ D ≤ D := inf_le_right
  have h : y ∈ V ⊓ D := ⟨hv,hd⟩
  rw [← moduleGerm_res (A := (holomorphicPushforward hp).obj A) k h s]
  suffices ht : rst ((holomorphicPushforward hp).obj A) k s = 0 by rw [ht,map_zero]
  let l : fiberTube hp.continuous (V ⊓ D) ≤ fiberTube hp.continuous D := fun _ hu ↦ hu.2
  change rst A l t = 0
  apply eq_of_moduleGerm_eq
  intro z hz'
  obtain ⟨x,hx'⟩ := Opens.mem_iSup.mp (hV (show z ∈ fiberTube hp.continuous V from hz'.1))
  rw [moduleGerm_res,← moduleGerm_res (A := A) (i x) hx' t,he,map_zero,map_zero]

variable [T2Space M]

include hc in
theorem surjective_directStalkMap (hf : (p ⁻¹' {y}).Finite) :
    Surjective (directStalkMap hp A y) := by
  intro v
  obtain ⟨P,hP,hs⟩ := hf.t2_separation
  choose D _ hd s he using fun x : ↥(p ⁻¹' {y}) ↦
    exists_moduleGerm (v x) (show x.val ∈ (⊤ : Opens M) from trivial)
  let W (x : ↥(p ⁻¹' {y})) : Opens M := D x ⊓ ⟨P x.val,(hP x.val).2⟩
  have hw (x : ↥(p ⁻¹' {y})) : x.val ∈ W x := ⟨hd x,(hP x.val).1⟩
  have i : ∀ x, W x ≤ D x := fun _ ↦ inf_le_left
  have j : ∀ x, W x ≤ iSup W := le_iSup W
  obtain ⟨t,ht⟩ := glue A j (fun _ h ↦ Opens.mem_iSup.mp h)
    (fun x z a ha hb ↦ Subtype.ext (hs.elim_set x.property z.property a ha.2 hb.2))
    (fun x ↦ rst A (i x) (s x))
  obtain ⟨V,hv,hV⟩ := small_fiberTube hp hc (D := iSup W) (fun x ↦ j x (hw x))
  refine ⟨moduleGerm ((holomorphicPushforward hp).obj A) hv (rst A hV t), ?_⟩
  funext x
  exact (directStalkComponent_germ hp A (show p x.val = y from x.property) hv (rst A hV t)).trans
    ((moduleGerm_res (A := A) hV _ t).trans
      ((moduleGerm_res (A := A) (j x) (hw x) t).symm.trans
        ((congrArg (moduleGerm A (hw x)) (ht x)).trans
          ((moduleGerm_res (A := A) (i x) (hw x) (s x)).trans (he x)))))

/-- Only the fiber at the point in question needs to be finite. -/
def directStalkEquiv (hf : (p ⁻¹' {y}).Finite) :
    moduleStalk ((holomorphicPushforward hp).obj A) y ≃ₗ[ℂ]
      (∀ x : ↥(p ⁻¹' {y}), moduleStalk A x.val) :=
  LinearEquiv.ofBijective (directStalkMap hp A y)
    ⟨injective_directStalkMap hp A hc y,surjective_directStalkMap hp A hc hf⟩

theorem directStalkEquiv_apply (hf : (p ⁻¹' {y}).Finite)
    (v : moduleStalk ((holomorphicPushforward hp).obj A) y) (z : ↥(p ⁻¹' {y})) :
    directStalkEquiv hp A hc hf v z =
      directStalkComponent hp A (show p z.val = y from z.property) v := rfl

end ComplexGeometry
