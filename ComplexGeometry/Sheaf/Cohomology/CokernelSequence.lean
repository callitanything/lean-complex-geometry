module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The short exact sequence for a composite ending in a monomorphism
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

variable {C : Type*} [Category* C] [Abelian C] {X Y Z T : C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The last three objects of the kernel-cokernel sequence. -/
def cokernelCompSequence : ShortComplex C :=
  (kernelCokernelCompSequence f g).sc (kernelCokernelCompSequence_exact f g).toIsComplex 3

theorem shortExact_cokernelCompSequence [Mono g] :
    (cokernelCompSequence f g).ShortExact := by
  have h := kernelCokernelCompSequence_exact f g
  exact ShortComplex.ShortExact.mk' (h.exact 3)
    ((h.exact 2).mono_g ((isZero_kernel_of_mono g).eq_of_src _ _))
    (inferInstanceAs (Epi ((kernelCokernelCompSequence f g).map' 4 5)))

/-- Replace the middle term by an isomorphic object. -/
def replaceMiddle (S : ShortComplex C) (e : S.X₂ ≅ T) : ShortComplex C :=
  ShortComplex.mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp)

theorem shortExact_replaceMiddle {S : ShortComplex C} (h : S.ShortExact) (e : S.X₂ ≅ T) :
    (replaceMiddle S e).ShortExact := by
  apply ShortComplex.shortExact_of_iso _ h
  exact ShortComplex.isoMk (CategoryTheory.Iso.refl _) e (CategoryTheory.Iso.refl _)
    (by simp [replaceMiddle]) (by simp [replaceMiddle])

end ComplexGeometry
