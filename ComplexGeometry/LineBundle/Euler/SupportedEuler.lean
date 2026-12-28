module

public import ComplexGeometry.Topology.Cohomology.Support.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass

/-!
# The Euler class of a complex line with support on a zero locus
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Bundle Module Set

namespace ComplexGeometry

open Singular

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {V : X → Type} [TopologicalSpace (TotalSpace ℂ V)] [∀ b, AddCommGroup (V b)]
  [∀ b, Module ℝ (V b)] [∀ b, Module ℂ (V b)] [∀ b, IsScalarTower ℝ ℂ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]

local instance : VectorBundle ℝ ℂ V := VectorBundle.restrictScalars ℝ ℂ ℂ V

variable {s : ∀ x, V x} (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
  {S : Set X} (hz : ∀ x ∉ S, s x ≠ 0)

def supportedEuler : Supported S integerCoefficients.{0} 2 :=
  TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hz) 2
    ((VectorBundleOrientation.reindex (finCongr (show 2 * finrank ℂ ℂ = 2 by simp))
      (VectorBundleOrientation.complex ℂ V)).thomClass Complex.finrank_real_complex)

theorem forget_supportedEuler :
    Supported.forget (supportedEuler hs hz) = complexEulerClass ℂ V (r := 0) (finrank_self ℂ) := by
  rw [complexEulerClass_def]
  exact (VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero
    _ Complex.finrank_real_complex hs hz).symm

/-- A complex frame reads the supported class as the pullback of the
standard local generator by the coefficient of the section. -/
theorem pullback_supportedEuler {T : Set Y} (g : C(Y, X)) (hg : MapsTo g Tᶜ Sᶜ)
    (e : Trivialization ℂ (π ℂ V)) [e.IsLinear ℂ] (he : ∀ y, g y ∈ e.baseSet)
    (σ : C(Y, ℂ)) (hσ : ∀ y, σ y = (e (TotalSpace.mk' ℂ (g y) (s (g y)))).2)
    (hn : MapsTo σ Tᶜ {0}ᶜ) :
    Supported.pullback g hg (supportedEuler hs hz) =
      Supported.pullback σ hn (Complex.orientation.localCohomologyClass
        Complex.finrank_real_complex) := by
  let f : C(X, TotalSpace ℂ V) := ⟨_, hs⟩
  have hn' : ∀ y ∉ T, ((f.comp g) y).snd ≠ 0 := fun y hy ↦ hz _ (hg hy)
  let := Trivialization.isLinear_restrictScalars ℝ ℂ e
  let o := VectorBundleOrientation.reindex (finCongr (show 2 * finrank ℂ ℂ = 2 by simp))
    (VectorBundleOrientation.complex ℂ V)
  unfold Supported.pullback supportedEuler
  erw [← TopPair.singularCohomologyMap_comp_apply,
    ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq f hz g hg rfl hn']
  exact o.singularCohomologyMap_thomPairMapOfNeZero_thomClass_of_mapsTo
    Complex.finrank_real_complex (f.comp g) e Subset.rfl he
    (fun _ hx ↦ VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation _ e hx)
    hn' σ hσ

end ComplexGeometry
