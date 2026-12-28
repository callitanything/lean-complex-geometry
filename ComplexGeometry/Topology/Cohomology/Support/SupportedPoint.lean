module

public import ComplexGeometry.Topology.Cohomology.Support.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding

/-!
# Reading a class supported at a point on a local orientation
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Set Module

namespace ComplexGeometry.Singular.Supported

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : ModuleCat.{0} ℤ} {n : ℕ} {x : X} {y : Y}

def localEval (o : LocalOrientation X x n) (a : Supported {x} M n) : M :=
  (TopPair.ofSubset (X := TopCat.of X) {x}ᶜ).singularKronecker ℤ n a o.val

theorem bijective_localEval {E : Type} [T1Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : OpenPartialHomeomorph X E) (hx : x ∈ φ.source)
    (hd : finrank ℝ E = n) (o : LocalOrientation X x n) :
    Function.Bijective (localEval (M := M) o) := by
  subst n
  exact (show localEval o = ⇑(o.cohomologyEquiv φ hx M) from
    funext fun a ↦ (o.cohomologyEquiv_apply φ hx M a).symm).symm ▸
    (o.cohomologyEquiv φ hx M).bijective

theorem localEval_pullback (f : C(Y, X)) (hf : f ⁻¹' {x} ⊆ {y})
    (o : LocalOrientation X x n) (u : LocalOrientation Y y n)
    (ho : localHomologyMap integerCoefficients.{0} f hf n u.val = o.val)
    (a : Supported {x} M n) :
    localEval u (pullback f (fun _ h h' ↦ h (hf h')) a) = localEval o a := by
  unfold localEval pullback
  erw [TopPair.singularKronecker_naturality, ConcreteCategory.comp_apply]
  rw [localHomologyMap_def] at ho
  erw [ho]

variable {U : Set X}

def nearPoint (hx : x ∈ U) (a : Supported {x} M n) : Supported ({⟨x,hx⟩} : Set U) M n :=
  pullback (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))
    (fun _ h h' ↦ h (Subtype.ext h')) a

theorem localEval_nearPoint [T1Space X] (hU : IsOpen U) (hx : x ∈ U)
    (o : LocalOrientation X x n) (a : Supported {x} M n) :
    localEval ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x,hx⟩ n).symm o)
      (nearPoint hx a) = localEval o a := by
  have h : (Subtype.val : U → X) ⁻¹' {x} ⊆ {⟨x,hx⟩} := fun _ hy ↦ Subtype.ext hy
  apply localEval_pullback (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)) h
  exact hU.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm ⟨x,hx⟩ o h

end ComplexGeometry.Singular.Supported
