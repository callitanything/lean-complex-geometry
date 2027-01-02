module

public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.LineBundle.Tensor.Local

/-!
# Functoriality of Picard groups

Pullback of an arbitrary line never uses a canonical determinant comparison.
It is defined on the quotient by all line bundle isomorphisms.
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] {f : X → M}
  (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

namespace PicardGroup

/-- Action on classes defined using a point-indexed representative. -/
def pullbackClass (a : PicardGroup E M) : PicardGroup F X :=
  Quotient.liftOn (s := LineCocycle.isoSetoid E M) a
    (fun L ↦ (L.pullback hf).picardClass) (by
      intro L K h
      obtain ⟨e⟩ := h
      exact (e.pullback hf).picardClass_eq
    )

theorem pullbackClass_picardClass (L : LineCocycle E M ι) :
    pullbackClass hf L.picardClass = (L.pullback hf).picardClass := by
  change (L.centered.pullback hf).picardClass = (L.pullback hf).picardClass
  exact (L.centeredIso.pullback hf).picardClass_eq

/-- Contravariant pullback, as a homomorphism of commutative groups. -/
def pullback : PicardGroup E M →* PicardGroup F X where
  toFun := pullbackClass hf
  map_one' := by
    change pullbackClass hf (LineCocycle.trivial E M).picardClass = _
    rw [pullbackClass_picardClass]
    change (LineCocycle.trivial F X).picardClass = _
    rfl
  map_mul' := by
    intro a b
    obtain ⟨L, rfl⟩ := exists_presentation a
    obtain ⟨K, rfl⟩ := exists_presentation b
    rw [← LineCocycle.picardClass_tensor, pullbackClass_picardClass,
      pullbackClass_picardClass, pullbackClass_picardClass,
      LineCocycle.pullback_tensor, LineCocycle.picardClass_tensor]

@[simp]
theorem pullback_picardClass (L : LineCocycle E M ι) :
    pullback hf L.picardClass = (L.pullback hf).picardClass := by
  exact pullbackClass_picardClass hf L

@[simp]
theorem pullback_id :
    pullback (contMDiff_id (I := 𝓘(ℂ, E)) (M := M)) = MonoidHom.id (PicardGroup E M) := by
  ext a
  obtain ⟨L, rfl⟩ := exists_presentation a
  simp

theorem pullback_comp {G Z : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace Z] [ChartedSpace G Z] {g : Z → X}
    (hg : ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, F) ∞ g) :
    pullback (hf.comp hg) = (pullback hg).comp (pullback hf) := by
  ext a
  obtain ⟨L, rfl⟩ := exists_presentation a
  simp only [MonoidHom.comp_apply, pullback_picardClass, LineCocycle.pullback_comp]

end PicardGroup

theorem LineCocycle.orderOf_pullback_dvd (L : LineCocycle E M ι) :
    orderOf (L.pullback hf).picardClass ∣ orderOf L.picardClass := by
  simpa only [PicardGroup.pullback_picardClass] using orderOf_map_dvd (PicardGroup.pullback hf) L.picardClass

theorem LineCocycle.IsTorsion.pullback {L : LineCocycle E M ι} (h : L.IsTorsion) :
    (L.pullback hf).IsTorsion := by
  obtain ⟨n, hn, ⟨t, ht⟩⟩ := h
  refine ⟨n, hn, ?_⟩
  rw [← LineCocycle.pullback_power]
  exact ⟨(L.power n).pullbackSections hf t, fun x ↦ ht (f x)⟩

end ComplexGeometry
