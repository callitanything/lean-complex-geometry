module

import ComplexGeometry.Surface.Classification.Table.EnriquesNumbers
import ComplexGeometry.Surface.Classification.EnriquesKodaira
public import ComplexGeometry.Manifold.Canonical.Cover.RootComponent
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.MinimalModel.Basic
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.Table.EnriquesCover
import ComplexGeometry.Surface.Classification.Table.EulerRecognition
import ComplexGeometry.Surface.Cover.EnriquesEuler
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The unramified K3 double cover of an Enriques surface
-/

@[expose] public noncomputable section

open Module TauCeti
open scoped ContDiff Manifold

namespace ComplexGeometry

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {n : ℕ} {s : canonicalPower E X n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

theorem MinimalModel.k3_iff (M : MinimalModel E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    IsK3Surface E M.Space ↔ canonicalOrder E M.Space = 1 ∧ eulerChar M.Space ≠ 0 := by
  obtain ⟨c,hc⟩ := M.exists_hasClass
  exact M.k3_iff_of_hasClass hc

theorem MinimalModel.enriques_iff (M : MinimalModel E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    IsEnriquesSurface E M.Space ↔ canonicalOrder E M.Space = 2 ∧ eulerChar M.Space ≠ 0 := by
  obtain ⟨c,hc⟩ := M.exists_hasClass
  exact M.enriques_iff_of_hasClass hc

theorem CanonicalRoot.k3_component (h : IsEnriquesSurface E X) :
    IsK3Surface E (CanonicalRoot.component a) :=
  a.k3_component_of_classes h MinimalModel.exists_hasClass

theorem CanonicalRoot.secondBetti_component_enriques (h : IsEnriquesSurface E X) :
    bettiNumber (CanonicalRoot.component a) 2 = 2 * bettiNumber X 2 + 2 :=
  a.secondBetti_component_of_k3 h (a.k3_component h)

theorem IsEnriquesSurface.exists_k3_double_cover (h : IsEnriquesSurface E X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (π : Y → X),
      IsK3Surface E Y ∧ IsCoveringMap π ∧ Function.Surjective π ∧
        IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ π ∧
        ∀ x, Nat.card {y : Y // π y = x} = 2 := by
  obtain ⟨t,ht,⟨b⟩⟩ := h.exists_double_root
  exact ⟨CanonicalRoot.component b, inferInstance, inferInstance, inferInstance,
    b.componentBase, b.k3_component h, b.isCoveringMap_componentBase,
    b.surjective_componentBase, b.isLocalDiffeomorph_componentBase, b.card_fiber_enriques h⟩

end ComplexGeometry
