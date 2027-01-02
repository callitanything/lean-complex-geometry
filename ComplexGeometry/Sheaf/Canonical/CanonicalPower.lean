module

import ComplexGeometry.Manifold.Canonical.Section.PowerLocal
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Canonical powers as sheaves of complex vector spaces

In degree `m`, use the existing section space on each open with its inherited
atlas. The sheaf property comes from locality of regularity in a fixed chart.
-/

@[expose] public noncomputable section

open Function TopologicalSpace CategoryTheory Opposite
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {m : ℤ} {U V : Opens M}

omit [FiniteDimensional ℂ E] in
theorem powerCoeff_inclusion (h : U ≤ V) (m : ℤ) (s : V → ℂ) {p x : U}
    (hx : x ∈ (chartAt E p).source) :
    powerCoeff E m (s ∘ Opens.inclusion h) p x =
      powerCoeff E m s (Opens.inclusion h p) (Opens.inclusion h x) := by
  have hx' : Opens.inclusion h x ∈ (chartAt E (Opens.inclusion h p)).source :=
    mem_chart_source_subtype_iff.mpr (mem_chart_source_subtype_iff.mp hx)
  unfold powerCoeff
  rw [transition_subtypeVal hx, transition_subtypeVal hx']
  rfl

theorem mem_canonicalPower_of_locally_on_open {f : U → ℂ}
    (h : ∀ x : U, ∃ (V : Opens M) (_ : x.val ∈ V) (i : V ≤ U),
      f ∘ Opens.inclusion i ∈ canonicalPower E V m) :
    f ∈ canonicalPower E U m := by
  rw [mem_canonicalPower_iff_at_self]
  intro x
  obtain ⟨V, hx, hVU, hf⟩ := h x
  let y : V := ⟨x.val, hx⟩
  have hy := (mem_canonicalPower_iff_at_self.mp hf) y
  have he : (powerCoeff E m f x) ∘ Opens.inclusion hVU =ᶠ[𝓝 y]
      powerCoeff E m (f ∘ Opens.inclusion hVU) y := by
    filter_upwards [(chartAt E y).open_source.mem_nhds (mem_chart_source E y)] with z hz
    exact (powerCoeff_inclusion hVU m f hz).symm
  have hh := hy.congr_of_eventuallyEq he
  have hh' := (contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) ∞).liftPropAt_iff_comp_inclusion hVU
    (powerCoeff E m f x) y
  exact hh'.mpr hh

variable (E M)

/-- A local condition on scalar coefficients in the preferred frames. -/
def canonicalPowerPredicate (m : ℤ) : TopCat.LocalPredicate (fun _ : TopCat.of M ↦ ℂ) where
  pred {U} f := f ∈ canonicalPower E U m
  res {U V} i f hf := (canonicalPowerRestrict i.le m ⟨f, hf⟩).property
  locality := by
    intro U f h
    apply mem_canonicalPower_of_locally_on_open
    intro x
    obtain ⟨V, hx, i, hi⟩ := h x
    exact ⟨V, hx, i.le, hi⟩

/-- The restriction linear maps, as a presheaf. -/
def canonicalPowerPresheaf (m : ℤ) : TopCat.Presheaf (ModuleCat.{u} ℂ) (TopCat.of M) where
  obj V := ModuleCat.of ℂ (canonicalPower E ↥(unop V) m)
  map i := ModuleCat.ofHom (canonicalPowerRestrict i.unop.le m)
  map_id := by
    intro U
    ext s x
    rfl
  map_comp := by
    intro U V W i j
    ext s x
    rfl

theorem isSheaf_canonicalPowerPresheaf (m : ℤ) :
    (canonicalPowerPresheaf E M m).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget _) _).mpr
  exact TopCat.subpresheafToTypes.isSheaf (canonicalPowerPredicate E M m)

/-- The sheaf of sections of an integral canonical power. -/
def canonicalPowerSheaf (m : ℤ) : TopCat.Sheaf (ModuleCat.{u} ℂ) (TopCat.of M) :=
  ⟨canonicalPowerPresheaf E M m, isSheaf_canonicalPowerPresheaf E M m⟩

variable {E M}

/-- Gluing without exposing category-theoretic conversions to the caller. -/
theorem existsUnique_canonicalPower_gluing {ι : Type*} (U : ι → Opens M)
    (s : ∀ i, canonicalPower E (U i) m)
    (h : ∀ i j, canonicalPowerRestrict (inf_le_left : U i ⊓ U j ≤ U i) m (s i) =
      canonicalPowerRestrict (inf_le_right : U i ⊓ U j ≤ U j) m (s j)) :
    ∃! t : canonicalPower E ↥(iSup U) m, ∀ i, canonicalPowerRestrict (le_iSup U i) m t = s i := by
  have hc : TopCat.Presheaf.IsCompatible (canonicalPowerSheaf E M m).obj U s := by
    exact h
  exact (canonicalPowerSheaf E M m).existsUnique_gluing U s hc

variable (E M)

/-- Identify sections on the manifold with sections of the sheaf over the top open. -/
def canonicalPowerTopEquiv (m : ℤ) :
    canonicalPower E M m ≃ₗ[ℂ] canonicalPower E (⊤ : Opens M) m :=
  LinearEquiv.ofBijective (canonicalPowerToOpen ⊤ m) (by
    constructor
    · intro a b hab
      apply Subtype.ext
      funext x
      exact congrFun (congrArg Subtype.val hab) ⟨x, trivial⟩
    · intro s
      let f : M → ℂ := fun x ↦ s.val ⟨x, trivial⟩
      have hs : Surjective (Subtype.val : (⊤ : Opens M) → M) := fun x ↦ ⟨⟨x, trivial⟩, rfl⟩
      have hf : f ∈ canonicalPower E M m := by
        apply (powerPullback_mem_iff (isLocalDiffeomorph_subtypeVal (⊤ : Opens M)) hs f).mp
        rw [powerPullback_subtypeVal]
        have he : f ∘ Subtype.val = s.val := by funext x; rfl
        rw [he]
        exact s.property
      refine ⟨⟨f, hf⟩, ?_⟩
      apply Subtype.ext
      rfl
  )

end ComplexGeometry
