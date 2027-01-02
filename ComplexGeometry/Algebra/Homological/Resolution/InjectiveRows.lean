module

import ComplexGeometry.Algebra.Homological.Resolution.ExactCokernelRow
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Simultaneous injective embeddings and the rows of syzygies
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u

namespace InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]

/-- The split row of injectives determined by the two end terms. -/
def splitRow (S : ShortComplex C) : ShortComplex C :=
  ShortComplex.mk (biprod.inl : Injective.under S.X₁ ⟶ _)
    (biprod.snd : _ ⟶ Injective.under S.X₃) (by simp)

def splitting (S : ShortComplex C) : (splitRow S).Splitting :=
  Splitting.ofHasBinaryBiproduct _ _

variable {S : ShortComplex C}

def inclusion (h : S.ShortExact) : S ⟶ splitRow S := by
  have := h.mono_f
  refine ShortComplex.homMk (Injective.ι _)
    (biprod.lift (Injective.factorThru (Injective.ι _) S.f) (S.g ≫ Injective.ι _))
    (Injective.ι _) ?_ ?_
  · change Injective.ι S.X₁ ≫ biprod.inl = _
    change _ = S.f ≫ biprod.lift (Injective.factorThru (Injective.ι S.X₁) S.f) (S.g ≫ Injective.ι S.X₃)
    apply biprod.hom_ext
    · erw [Category.assoc,Category.assoc,biprod.inl_fst,biprod.lift_fst,Category.comp_id,
        Injective.comp_factorThru]
    · erw [Category.assoc,Category.assoc,biprod.inl_snd,biprod.lift_snd,← Category.assoc S.f,
        S.zero,zero_comp,comp_zero]
  · exact biprod.lift_snd _ _

variable (h : S.ShortExact)

theorem mono_inclusion : Mono (inclusion h) := by
  have := h.mono_f
  have : Mono (splitRow S).f := (splitting S).mono_f
  have : Mono (inclusion h).τ₁ := inferInstanceAs (Mono (Injective.ι S.X₁))
  have : Mono (inclusion h).τ₃ := inferInstanceAs (Mono (Injective.ι S.X₃))
  have := mono_τ₂_of_exact_of_mono (inclusion h) h.exact
  constructor
  intro A f g he
  apply ShortComplex.Hom.ext
  · exact (cancel_mono (inclusion h).τ₁).mp (congrArg ShortComplex.Hom.τ₁ he)
  · exact (cancel_mono (inclusion h).τ₂).mp (congrArg ShortComplex.Hom.τ₂ he)
  · exact (cancel_mono (inclusion h).τ₃).mp (congrArg ShortComplex.Hom.τ₃ he)

theorem next_exact : (cokernel (inclusion h)).ShortExact := by
  have := mono_inclusion h
  exact shortExact_cokernel _ h (splitting S).shortExact

def syzygies (h : S.ShortExact) : ℕ → {T : ShortComplex C // T.ShortExact}
  | 0 => ⟨S,h⟩
  | n+1 => ⟨cokernel (inclusion (syzygies h n).property), next_exact _⟩

abbrev term (n : ℕ) := splitRow (syzygies h n).val

def project (n : ℕ) : term h n ⟶ (syzygies h (n+1)).val :=
  cokernel.π (inclusion (syzygies h n).property)

theorem inclusion_project (n : ℕ) :
    inclusion (syzygies h n).property ≫ project h n = 0 :=
  cokernel.condition _

def differential (n : ℕ) : term h n ⟶ term h (n+1) :=
  project h n ≫ inclusion (syzygies h (n+1)).property

theorem inclusion_differential (n : ℕ) :
    inclusion (syzygies h n).property ≫ differential h n = 0 := by
  unfold differential
  rw [← Category.assoc,inclusion_project,zero_comp]

theorem differential_differential (n : ℕ) :
    differential h n ≫ differential h (n+1) = 0 := by
  rw [differential,Category.assoc,inclusion_differential,comp_zero]

end InjectiveHorseshoe

end ComplexGeometry
