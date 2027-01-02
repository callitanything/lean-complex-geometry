module

public import ComplexGeometry.LineBundle.Projection.FiniteCover
import ComplexGeometry.Manifold.Canonical.Section.PowerLocal

/-!
# Restricting a decomposition of sections to an open set

The preferred charts on the open and on the ambient space have the
same transition germs. This keeps the original coefficients when one
restricts a twist, including in negative degrees.
-/

@[expose] public noncomputable section

open Function TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  {π : X → Y} {G ι : Type*} [Group G] [Finite G]
  {A : G → X → X} {χ : G →* ℂˣ} {w : X → ℂ}
  (L : LineCocycle E Y ι)

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
  (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
  (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
  (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
  (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
  (ha₁ : ∀ x, A 1 x = x) (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)

/-- The signed twist commutes with restriction, on section spaces. -/
theorem twist_sectionsOn (U : Opens Y) (m : ℤ) :
    (L.twist m).sectionsOn U = ((L.restrict U).twist m).sections := by
  ext f
  rw [LineCocycle.mem_sections_iff_at_index, LineCocycle.mem_sections_iff_at_index]
  constructor
  · intro h x
    have hh := h x
    apply hh.congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    change (L.factor (L.indexAt y.val) (L.indexAt x.val) y.val *
      transition E y x y ^ m) * f y =
      (L.factor (L.indexAt y.val) (L.indexAt x.val) y.val *
      transition E y.val x.val y.val ^ m) * f y
    rw [transition_subtypeVal hy]
  · intro h x
    have hh := h x
    apply hh.congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    change (L.factor (L.indexAt y.val) (L.indexAt x.val) y.val *
      transition E y.val x.val y.val ^ m) * f y =
      (L.factor (L.indexAt y.val) (L.indexAt x.val) y.val *
      transition E y x y ^ m) * f y
    rw [transition_subtypeVal hy]

/-- Compare the coefficient functions without changing their values. -/
def twistRestrictEquiv (U : Opens Y) (m : ℤ) :
    ((L.restrict U).twist m).sections ≃ₗ[ℂ] (L.twist m).sectionsOn U :=
  LinearEquiv.ofEq _ _ (L.twist_sectionsOn U m).symm

/-- Decompose sections of the pulled-back line over the inverse image of an open. -/
def twistedDecompositionOn (U : Opens Y) :
    (L.pullback hπ.contMDiff).sectionsOn (openPreimage hπ U) ≃ₗ[ℂ]
      ((i : Fin (Nat.card G)) → (L.twist (-(i.val : ℤ))).sectionsOn U) :=
  ((L.restrict U).twistedDecomposition (isLocalDiffeomorph_openProjection hπ U)
    (surjective_openProjection hπ hs U)
    (contMDiff_openDeck hπ hover ha U) (openProjection_comp_openDeck hπ hover U)
    (openDeck_transitive hπ hover ht U)
    (canonicalPowerToOpen (openPreimage hπ U) 1 ⟨w, hw⟩).property
    (fun x ↦ hw₀ x.val) (powerPullback_openDeck hπ hover ha hχ U)
    (fun x ↦ Subtype.ext (ha₁ x.val)) (fun g k x ↦ Subtype.ext (ham g k x.val)) hinj).trans
    (LinearEquiv.piCongrRight fun i ↦ L.twistRestrictEquiv U (-(i.val : ℤ)))

theorem twistedDecompositionOn_symm_apply {U : Opens Y}
    (s : (i : Fin (Nat.card G)) → (L.twist (-(i.val : ℤ))).sectionsOn U)
    (x : openPreimage hπ U) :
    ((L.twistedDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U).symm s).val x =
      ∑ i : Fin (Nat.card G), mapJacobian E π x.val (π x.val) x.val ^ (-(i.val : ℤ)) *
        (s i).val (openProjection hπ U x) * w x.val ^ i.val := by
  change (((L.restrict U).twistedDecomposition
    (isLocalDiffeomorph_openProjection hπ U) (surjective_openProjection hπ hs U)
    (contMDiff_openDeck hπ hover ha U) (openProjection_comp_openDeck hπ hover U)
    (openDeck_transitive hπ hover ht U)
    (canonicalPowerToOpen (openPreimage hπ U) 1 ⟨w, hw⟩).property
    (fun x ↦ hw₀ x.val) (powerPullback_openDeck hπ hover ha hχ U)
    (fun x ↦ Subtype.ext (ha₁ x.val)) (fun g k x ↦ Subtype.ext (ham g k x.val)) hinj).symm
      (fun i ↦ (L.twistRestrictEquiv U (-(i.val : ℤ))).symm (s i))).val x = _
  simpa [twistRestrictEquiv, mapJacobian_openProjection] using
    (L.restrict U).twistedDecomposition_symm_apply
      (isLocalDiffeomorph_openProjection hπ U) (surjective_openProjection hπ hs U)
      (contMDiff_openDeck hπ hover ha U) (openProjection_comp_openDeck hπ hover U)
      (openDeck_transitive hπ hover ht U)
      (canonicalPowerToOpen (openPreimage hπ U) 1 ⟨w, hw⟩).property
      (fun x ↦ hw₀ x.val) (powerPullback_openDeck hπ hover ha hχ U)
      (fun x ↦ Subtype.ext (ha₁ x.val)) (fun g k x ↦ Subtype.ext (ham g k x.val)) hinj
      (fun i ↦ (L.twistRestrictEquiv U (-(i.val : ℤ))).symm (s i)) x

end ComplexGeometry.LineCocycle
