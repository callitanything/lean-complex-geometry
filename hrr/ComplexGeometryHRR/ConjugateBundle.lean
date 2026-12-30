module

public import AtiyahSinger.Topology.ComplexLineConjugation
public import Mathlib.Topology.Algebra.Module.Star

@[expose] public section

/-! Conjugate the scalar action while keeping the actual total space. -/

noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle

universe u

/-- Conjugate scalar multiplication on the same additive group. -/
def Bar (V : Type u) := V

namespace Bar

variable (V : Type u)

instance [AddCommGroup V] : AddCommGroup (Bar V) := inferInstanceAs (AddCommGroup V)

instance [AddCommGroup V] [Module ℂ V] : Module ℂ (Bar V) :=
  Module.compHom V (starRingEnd ℂ)

def conjugate [AddCommGroup V] [Module ℂ V] : V ≃ₗ⋆[ℂ] Bar V where
  toFun := fun v ↦ v
  invFun := fun v ↦ v
  map_add' _ _ := rfl
  map_smul' c v := by
    change c • v = star (star c) • v
    rw [star_star]
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_bar [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Module.finrank ℂ (Bar V) = Module.finrank ℂ V := by
  let c := (Module.finBasis ℂ V).equivFun
  let f := ((conjugate V).symm.trans c).trans (starLinearEquiv ℂ)
  exact f.finrank_eq.trans c.finrank_eq.symm

variable {X : Type u} (E : X → Type u)
  [TopologicalSpace (TotalSpace Unit E)]

instance total : TopologicalSpace (TotalSpace Unit (fun x ↦ Bar (E x))) :=
  inferInstanceAs (TopologicalSpace (TotalSpace Unit E))

theorem continuous_conjugate [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] :
    Continuous (fun z : TotalSpace Unit E ↦
      (⟨z.proj, conjugate (E z.proj) z.snd⟩ : TotalSpace Unit (fun x ↦ Bar (E x)))) :=
  continuous_id

variable [TopologicalSpace X]

/-- Conjugating every coordinate of an original chart makes it linear
for the new complex scalar action, with the same base open set. -/
instance finiteRank [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [IsFiniteRank E] :
    IsFiniteRank (fun x ↦ Bar (E x)) := by
  constructor
  intro x
  obtain ⟨r, e, hx, he⟩ := IsFiniteRank.exists_linear_trivialization (E := E) x
  let c := (starL ℂ : (Fin r → ℂ) ≃L⋆[ℂ] (Fin r → ℂ)).toHomeomorph
  refine ⟨r, e.transFiberHomeomorph c, hx, fun y hy ↦ ?_⟩
  constructor
  · intro a b
    exact ((congrArg star ((he y hy).map_add a b)).trans (star_add _ _))
  · intro a b
    exact (congrArg star ((he y hy).map_smul (star a) b)).trans
      ((star_smul _ _).trans (congrArg (· • (star (e ⟨y, b⟩).2)) (star_star a)))

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [IsFiniteRank E]

theorem line (hr : ∀ x, Module.finrank ℂ (E x) = 1) :
    ∀ x, Module.finrank ℂ (Bar (E x)) = 1 := by
  intro x
  let := finite_fiber (E := E) x
  exact (finrank_bar (E x)).trans (hr x)

/-- A complex-linear bundle isomorphism induces one on conjugates. -/
def map {F : X → Type u} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit F)] (e : Iso E F) :
    Iso (fun x ↦ Bar (E x)) (fun x ↦ Bar (F x)) where
  linearEquiv x := ((conjugate (E x)).symm.trans (e.linearEquiv x)).trans (conjugate (F x))
  continuous_total := e.continuous_total
  continuous_symm := e.continuous_symm

end Bar
end IndexInterop
