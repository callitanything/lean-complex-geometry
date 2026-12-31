module

public import ComplexGeometry.Fibration.Canonical.ProportionalFiber

/-!
# Changing the target line in component presentations

The factors, weights and transverse arcs stay fixed.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {b : B} {q : ℚ}
  {ν : Type*} {N : LineCocycle E M ν}

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem Presents.map_iso {J : Type*} [Fintype J] {κ : J → Type*}
    {A : ∀ j, LineCocycle E M (κ j)} {s : ∀ j, (A j).sections} {a : J → ℕ}
    (h : Presents A s a u) (φ : L.Iso N) :
    Presents A s a (φ.sectionsEquiv u) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.trans φ, ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val he) x
  simp only [Iso.sectionsEquiv_apply, Iso.trans_hom_apply] at hh ⊢
  rw [← hh, mul_assoc]

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem HasFiberRatioAt.map_iso (h : HasFiberRatioAt hp u b q) (φ : L.Iso N) :
    HasFiberRatioAt hp (φ.sectionsEquiv u) b q := by
  rcases h with ⟨hq, hu⟩ | ⟨U, hb, hchart, t, ht, J, hJ, hne, κ, A, s, m, a,
    hT, hu, ha, hm, hq⟩
  · left
    refine ⟨hq, ?_⟩
    intro x hx
    rw [Iso.sectionsEquiv_apply]
    exact mul_ne_zero (φ.ne_zero x) (hu x hx)
  · let _ : Fintype J := hJ
    let V := fiberTube hp.continuous U
    let ψ := φ.pullback (contMDiff_subtypeVal (U := V))
    have he : ψ.sectionsEquiv (L.toOpen V u) = N.toOpen V (φ.sectionsEquiv u) := by
      apply Subtype.ext
      rfl
    refine Or.inr ⟨U, hb, hchart, t, ht, J, hJ, hne, κ, A, s, m, a,
      hT, ?_, ha, hm, hq⟩
    rw [← he]
    exact hu.map_iso ψ

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem HasProportionalFiberAt.map_iso (h : HasProportionalFiberAt hp u b q) (φ : L.Iso N) :
    HasProportionalFiberAt hp (φ.sectionsEquiv u) b q := by
  rcases h with ⟨hq, hu⟩ | ⟨U, hb, hchart, t, ht, J, hJ, hne, κ, A, s, m, a,
    hT, hu, ha, hm, hq⟩
  · left
    refine ⟨hq, ?_⟩
    intro x hx
    rw [Iso.sectionsEquiv_apply]
    exact mul_ne_zero (φ.ne_zero x) (hu x hx)
  · let _ : Fintype J := hJ
    let V := fiberTube hp.continuous U
    let ψ := φ.pullback (contMDiff_subtypeVal (U := V))
    have he : ψ.sectionsEquiv (L.toOpen V u) = N.toOpen V (φ.sectionsEquiv u) := by
      apply Subtype.ext
      rfl
    refine Or.inr ⟨U, hb, hchart, t, ht, J, hJ, hne, κ, A, s, m, a,
      hT, ?_, ha, hm, hq⟩
    rw [← he]
    exact hu.map_iso ψ

end ComplexGeometry.LineCocycle
