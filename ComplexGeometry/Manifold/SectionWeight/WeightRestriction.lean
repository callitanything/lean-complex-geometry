module

public import ComplexGeometry.Manifold.SectionWeight.WeightDescent
public import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Descent on all opens of the base

We take the full preimage of each open, without choosing new connected
components. The character and the frame are fixed before restricting.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E X Y G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  [Group G] {π : X → Y} {A : G → X → X} {χ : G →* ℂˣ} {w : X → ℂ}

/-- The full inverse image with its open-subset charts. -/
abbrev openPreimage (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (U : Opens Y) :
    Opens X := Opens.comap ⟨π, hπ.contMDiff.continuous⟩ U

/-- The map from the full inverse image to the given open. -/
def openProjection (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (U : Opens Y) :
    openPreimage hπ U → U := fun x ↦ ⟨π x, x.2⟩

/-- The induced deck transformations on the full preimage of an open. -/
def openDeck (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    (hover : ∀ g, π ∘ A g = π) (U : Opens Y) (g : G) :
    openPreimage hπ U → openPreimage hπ U :=
  fun x ↦ ⟨A g x, show π (A g x) ∈ U from
    (show π x = π (A g x) from (congrFun (hover g) x).symm) ▸ (show π x ∈ U from x.2)⟩

section

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
  (hover : ∀ g, π ∘ A g = π)

section

omit [IsManifold 𝓘(ℂ, E) ∞ X] [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem openPreimage_mono : Monotone (openPreimage hπ) := by
  intro U V h x hx
  exact h hx

theorem isLocalDiffeomorph_openProjection (U : Opens Y) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (openProjection hπ U) := by
  exact isLocalDiffeomorph_openRestrict hπ (fun _ hx ↦ hx)

theorem surjective_openProjection (hs : Surjective π) (U : Opens Y) :
    Surjective (openProjection hπ U) := by
  intro y
  obtain ⟨x, hx⟩ := hs y.val
  have hxU : π x ∈ U := by rw [hx]; exact y.property
  exact ⟨⟨x, hxU⟩, Subtype.ext hx⟩

end

theorem mapJacobian_openProjection {U : Opens Y} (x : openPreimage hπ U) :
    mapJacobian E (openProjection hπ U) x (openProjection hπ U x) x =
      mapJacobian E π x.val (π x.val) x.val := by
  have he := congrFun (powerPullback_openRestrict hπ.contMDiff
    (U := openPreimage hπ U) (T := U) (fun _ hx ↦ hx) 1 (fun _ ↦ 1)) x
  change mapJacobian E (fun z : openPreimage hπ U ↦ (⟨π z, z.property⟩ : U)) x (⟨π x, x.property⟩ : U) x = _
  simpa [powerPullback] using he

section

omit [IsManifold 𝓘(ℂ, E) ∞ X] [IsManifold 𝓘(ℂ, E) ∞ Y] [Group G]

theorem contMDiff_openDeck (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g))
    (U : Opens Y) (g : G) : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (openDeck hπ hover U g) := by
  apply (ContMDiff.subtypeVal_comp_iff (openPreimage hπ U) _).mp
  exact (ha g).comp contMDiff_subtypeVal

theorem openProjection_comp_openDeck (U : Opens Y) (g : G) :
    openProjection hπ U ∘ openDeck hπ hover U g = openProjection hπ U := by
  funext x
  apply Subtype.ext
  exact congrFun (hover g) x

theorem openDeck_transitive (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
    (U : Opens Y) (x y : openPreimage hπ U) (hxy : openProjection hπ U x = openProjection hπ U y) :
    ∃ g, openDeck hπ hover U g x = y := by
  obtain ⟨g, hg⟩ := ht x.val y.val (congrArg Subtype.val hxy)
  exact ⟨g, Subtype.ext hg⟩

end

omit [IsManifold 𝓘(ℂ, E) ∞ Y] in
theorem powerPullback_openDeck (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g))
    (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w) (U : Opens Y) (g : G) :
    powerPullback E (openDeck hπ hover U g) 1 (w ∘ Subtype.val) =
      (χ g : ℂ) • (w ∘ Subtype.val) := by
  have he := powerPullback_openRestrict (ha g)
    (U := openPreimage hπ U) (T := openPreimage hπ U)
    (fun x hx ↦ by
      change π (A g x) ∈ U
      rw [show π (A g x) = π x from congrFun (hover g) x]
      exact hx) 1 w
  rw [hχ g] at he
  exact he

/-- Restrict an eigenfunction over an inclusion of base opens. -/
def weightRestrict (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    (hover : ∀ g, π ∘ A g = π) {U V : Opens Y} (h : V ≤ U) (χ : G →* ℂˣ) (i : ℤ) :
    weightFunctions E (openDeck hπ hover U) χ i →ₗ[ℂ]
      weightFunctions E (openDeck hπ hover V) χ i :=
  weightFunctions.precomp (contMDiff_inclusion (openPreimage_mono hπ h)) (fun _ ↦ rfl) χ i

end

variable [FiniteDimensional ℂ E]

/-- On every open, descent gives the `(-i)`th power on the base. -/
def weightDescentOn (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
    (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
    (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
    (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
    (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
    (U : Opens Y) (i : ℤ) :
    weightFunctions E (openDeck hπ hover U) χ i ≃ₗ[ℂ] canonicalPower E U (-i) :=
  weightDescent (isLocalDiffeomorph_openProjection hπ U) (surjective_openProjection hπ hs U)
    (contMDiff_openDeck hπ hover ha U) (openProjection_comp_openDeck hπ hover U)
    (openDeck_transitive hπ hover ht U)
    (canonicalPowerToOpen (openPreimage hπ U) 1 ⟨w, hw⟩).property
    (fun x ↦ hw₀ x.val) (powerPullback_openDeck hπ hover ha hχ U) i

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
  (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
  (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
  (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
  (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
  {U V : Opens Y} {i : ℤ}

theorem weightDescentOn_symm_apply (s : canonicalPower E U (-i)) (x : openPreimage hπ U) :
    ((weightDescentOn hπ hs ha hover ht hw hw₀ hχ U i).symm s).val x =
      mapJacobian E π x.val (π x.val) x.val ^ (-i) * s.val (openProjection hπ U x) * w x.val ^ i := by
  change (powerPullback E (openProjection hπ U) (-i) s.val * (fun z : openPreimage hπ U ↦ w z.val) ^ i) x = _
  simp [powerPullback, mapJacobian_openProjection]

theorem canonicalPowerRestrict_weightDescentOn (h : V ≤ U)
    (u : weightFunctions E (openDeck hπ hover U) χ i) :
    canonicalPowerRestrict h (-i) (weightDescentOn hπ hs ha hover ht hw hw₀ hχ U i u) =
      weightDescentOn hπ hs ha hover ht hw hw₀ hχ V i (weightRestrict hπ hover h χ i u) := by
  apply (weightDescentOn hπ hs ha hover ht hw hw₀ hχ V i).symm.injective
  apply Subtype.ext
  funext x
  rw [weightDescentOn_symm_apply]
  have he := congrFun (congrArg Subtype.val
    ((weightDescentOn hπ hs ha hover ht hw hw₀ hχ U i).symm_apply_apply u))
    (Opens.inclusion (openPreimage_mono hπ h) x)
  rw [weightDescentOn_symm_apply] at he
  simpa [weightRestrict, weightFunctions.precomp, openProjection, canonicalPowerRestrict] using he

end ComplexGeometry
