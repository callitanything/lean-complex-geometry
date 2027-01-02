module

import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.LineBundle.Presentation

/-!
# Isomorphism classes of holomorphic line bundles

Representatives indexed by points suffice for all atlases. No classification
by sheaf cohomology is used in this definition of the Picard group.
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Isomorphism as an equivalence relation on point-indexed presentations. -/
def LineCocycle.isoSetoid (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    Setoid (LineCocycle E M M) where
  r L K := Nonempty (L.Iso K)
  iseqv := by
    constructor
    · intro L
      exact ⟨LineCocycle.Iso.refl L⟩
    · rintro L K ⟨e⟩
      exact ⟨e.symm⟩
    · rintro L K N ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩

/-- The Picard group of a complex manifold, written multiplicatively. -/
def PicardGroup (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  Quotient (LineCocycle.isoSetoid E M)

/-- Class of a line bundle presented on an arbitrary atlas. -/
def LineCocycle.picardClass (L : LineCocycle E M ι) : PicardGroup E M :=
  Quotient.mk (LineCocycle.isoSetoid E M) L.centered

/-- Two line cocycles have the same Picard class exactly when they are isomorphic. -/
theorem LineCocycle.picardClass_eq_iff (L : LineCocycle E M ι) (K : LineCocycle E M κ) :
    L.picardClass = K.picardClass ↔ Nonempty (L.Iso K) := by
  constructor
  · intro h
    obtain ⟨e⟩ := Quotient.exact h
    exact ⟨L.centeredIso.symm.trans (e.trans K.centeredIso)⟩
  · rintro ⟨e⟩
    apply Quotient.sound
    exact ⟨L.centeredIso.trans (e.trans K.centeredIso.symm)⟩

/-- An isomorphism of line cocycles identifies their Picard classes. -/
theorem LineCocycle.Iso.picardClass_eq {L : LineCocycle E M ι} {K : LineCocycle E M κ}
    (e : L.Iso K) : L.picardClass = K.picardClass := by
  exact (LineCocycle.picardClass_eq_iff _ _).mpr ⟨e⟩

namespace PicardGroup

theorem exists_presentation (a : PicardGroup E M) :
    ∃ L : LineCocycle E M M, L.picardClass = a := by
  induction a using Quotient.inductionOn with
  | _ L =>
    exact ⟨L, Quotient.sound ⟨L.centeredIso⟩⟩

/-- Induct using a representative indexed by the points of the base. -/
@[elab_as_elim]
theorem inductionOn {p : PicardGroup E M → Prop} (a : PicardGroup E M)
    (h : ∀ L : LineCocycle E M M, p L.picardClass) : p a := by
  obtain ⟨L, rfl⟩ := exists_presentation a
  exact h L

instance instOne : One (PicardGroup E M) := ⟨(LineCocycle.trivial E M).picardClass⟩

instance instMul : Mul (PicardGroup E M) where
  mul a b := Quotient.liftOn₂ (s₁ := LineCocycle.isoSetoid E M)
    (s₂ := LineCocycle.isoSetoid E M) a b (fun L K ↦ (L.tensor K).picardClass) (by
      intro L L' K K' hL hK
      obtain ⟨e⟩ := hL
      obtain ⟨f⟩ := hK
      exact (e.tensor f).picardClass_eq
    )

instance instInv : Inv (PicardGroup E M) where
  inv a := Quotient.liftOn (s := LineCocycle.isoSetoid E M) a
    (fun L ↦ (L.power (-1)).picardClass) (by
      intro L K h
      obtain ⟨e⟩ := h
      exact (e.power (-1)).picardClass_eq
    )

end PicardGroup

namespace LineCocycle

theorem picardClass_trivial (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    (trivial E M).picardClass = 1 := by
  rfl

theorem picardClass_tensor (L : LineCocycle E M ι) (K : LineCocycle E M κ) :
    (L.tensor K).picardClass = L.picardClass * K.picardClass := by
  exact (L.centeredIso.tensor K.centeredIso).symm.picardClass_eq

theorem picardClass_dual (L : LineCocycle E M ι) :
    (L.power (-1)).picardClass = L.picardClass⁻¹ := by
  exact (L.centeredIso.power (-1)).symm.picardClass_eq

theorem picardClass_eq_one_iff (L : LineCocycle E M ι) :
    L.picardClass = 1 ↔ L.IsTrivial := by
  rw [← picardClass_trivial, picardClass_eq_iff, L.isTrivial_iff_iso]
  constructor <;> rintro ⟨e⟩ <;> exact ⟨e.symm⟩

end LineCocycle

instance PicardGroup.instCommGroup : CommGroup (PicardGroup E M) where
  mul_assoc := by
    intro a b c
    obtain ⟨L, rfl⟩ := PicardGroup.exists_presentation a
    obtain ⟨K, rfl⟩ := PicardGroup.exists_presentation b
    obtain ⟨N, rfl⟩ := PicardGroup.exists_presentation c
    rw [← LineCocycle.picardClass_tensor, ← LineCocycle.picardClass_tensor,
      ← LineCocycle.picardClass_tensor, ← LineCocycle.picardClass_tensor]
    exact (LineCocycle.tensorAssoc L K N).picardClass_eq
  one_mul := by
    intro a
    obtain ⟨L, rfl⟩ := PicardGroup.exists_presentation a
    rw [← LineCocycle.picardClass_trivial E M, ← LineCocycle.picardClass_tensor]
    exact (LineCocycle.trivialTensor L).picardClass_eq
  mul_one := by
    intro a
    obtain ⟨L, rfl⟩ := PicardGroup.exists_presentation a
    rw [← LineCocycle.picardClass_trivial E M, ← LineCocycle.picardClass_tensor]
    exact (LineCocycle.tensorTrivial L).picardClass_eq
  inv_mul_cancel := by
    intro a
    obtain ⟨L, rfl⟩ := PicardGroup.exists_presentation a
    rw [← LineCocycle.picardClass_dual, ← LineCocycle.picardClass_tensor,
      ← LineCocycle.picardClass_trivial E M]
    exact (LineCocycle.dualTensor L).picardClass_eq
  mul_comm := by
    intro a b
    obtain ⟨L, rfl⟩ := PicardGroup.exists_presentation a
    obtain ⟨K, rfl⟩ := PicardGroup.exists_presentation b
    rw [← LineCocycle.picardClass_tensor, ← LineCocycle.picardClass_tensor]
    exact (LineCocycle.tensorComm L K).picardClass_eq

end ComplexGeometry
