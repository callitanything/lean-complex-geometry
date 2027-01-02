module

public import ComplexGeometry.LineBundle.Root.Component.Basic
import ComplexGeometry.LineBundle.Root.Equiv
import ComplexGeometry.Manifold.Covering.CoverComponentEquiv
public import ComplexGeometry.LineBundle.Root.Change

/-!
# Independence of the chosen component and of a frame

On a noncompact base the change of frame must itself have a root.
On a compact connected base an isomorphism of the lines suffices.
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [ConnectedSpace M] (a : L.Root s hn hs)

variable {κ : Type*} {K : LineCocycle E M κ}
  {t : (K.power n).sections} {ht : ∀ x, t.val x ≠ 0}
  (b : K.Root t hn ht) (e : L.Iso K)

include e in
theorem exists_componentEquiv_of_change (h : ∀ x, e.hom.val x ^ n * s.val x = t.val x) :
    ∃ φ : component a ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ component b,
      (∀ x, componentBase b (φ x) = componentBase a x) ∧
      ∃ ζ : rootsOfUnity n ℂ, ∀ x, (φ x).val = ζ • change (ht := ht) e h x.val := by
  let := ChartedSpace.locallyConnectedSpace E (L.Root s hn hs)
  let := ChartedSpace.locallyConnectedSpace E (K.Root t hn ht)
  obtain ⟨φ, ζ, hφ, hbase⟩ := exists_componentEquiv_of_homeomorph
    (p := base (s := s) (hn := hn) (hs := hs))
    (q := base (s := t) (hn := hn) (hs := ht))
    isLocalDiffeomorph_base isLocalDiffeomorph_base base_smul
    (fun x y h ↦ (existsUnique_smul h).exists) a b (surjective_componentBase b)
    (changeHomeomorph e h) (fun _ ↦ rfl)
  exact ⟨φ, hbase, ζ, hφ⟩

include e in
theorem componentGroup_eq_of_change (h : ∀ x, e.hom.val x ^ n * s.val x = t.val x) :
    componentGroup a = componentGroup b := by
  obtain ⟨φ, _, ζ, hφ⟩ := exists_componentEquiv_of_change a b e h
  let F : L.Root s hn hs ≃ₜ K.Root t hn ht :=
    (changeHomeomorph e h).trans (Homeomorph.smul ζ)
  have ha : F a ∈ connectedComponent b := by
    have hh := hφ ⟨a, mem_connectedComponent⟩
    change (φ ⟨a, mem_connectedComponent⟩).val = F a at hh
    rw [← hh]
    exact (φ ⟨a, mem_connectedComponent⟩).property
  have he (g : rootsOfUnity n ℂ) (x : L.Root s hn hs) : F (g • x) = g • F x := by
    change ζ • change e h (g • x) = g • (ζ • change e h x)
    have hx := changeHomeomorph_smul (hn := hn) (hs := hs) (ht := ht) e h g x
    change change e h (g • x) = g • change e h x at hx
    rw [hx, smul_smul, smul_smul, mul_comm]
  exact componentStabilizer_eq_of_equivariant_homeomorph F ha he

variable [CompactSpace M]

include e in
theorem exists_componentEquiv :
    ∃ φ : component a ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ component b,
      ∀ x, componentBase b (φ x) = componentBase a x := by
  obtain ⟨c, hc, he⟩ := exists_rescaling e hn hs ht
  let e' : L.Iso K := ⟨c • e.hom, fun x ↦ by
    change c * e.hom.val x ≠ 0
    exact mul_ne_zero hc (e.ne_zero x)⟩
  have he' : ∀ x, e'.hom.val x ^ n * s.val x = t.val x := he
  obtain ⟨φ, hφ, _⟩ := exists_componentEquiv_of_change a b e' he'
  exact ⟨φ, hφ⟩

include e in
theorem componentGroup_eq : componentGroup a = componentGroup b := by
  obtain ⟨c, hc, he⟩ := exists_rescaling e hn hs ht
  let e' : L.Iso K := ⟨c • e.hom, fun x ↦ by
    change c * e.hom.val x ≠ 0
    exact mul_ne_zero hc (e.ne_zero x)⟩
  have he' : ∀ x, e'.hom.val x ^ n * s.val x = t.val x := he
  exact componentGroup_eq_of_change a b e' he

end ComplexGeometry.LineCocycle.Root
