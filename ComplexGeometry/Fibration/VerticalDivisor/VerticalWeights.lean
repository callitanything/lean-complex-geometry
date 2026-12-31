module

public import ComplexGeometry.Fibration.VerticalDivisor.VerticalOrder

/-!
# From two component presentations to the whole-fiber order

The same finite family suffices for all powers of the numerator.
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
  {b : B}

  {U : Opens B} {J : Type*} [Fintype J] [Nonempty J] {κ : J → Type*}
  {A : ∀ j, LineCocycle E (fiberTube hp.continuous U) (κ j)}
  {s : ∀ j, (A j).sections} {m a : J → ℕ} {t : HolomorphicFunction ℂ U}

theorem hasVerticalOrderAt_of_presentations
    (ho : IsOpenMap p) (hb : b ∈ U) (hU : (U : Set B) ⊆ (chartAt ℂ b).source)
    (ht : ∀ z : U, t z = curveParameter b z.val)
    (hT : Presents A s m (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)))
    (hu : Presents A s a (L.toOpen (fiberTube hp.continuous U) u))
    (ha : HasTransverseArcs A s) (hm : ∀ j, 0 < m j) (k : ℕ) :
    HasVerticalOrderAt hp (L.powSection u k) b (fiberFloor m a k) := by
  obtain ⟨t', ht', htval⟩ := exists_singleParameter_on hb hU
  have he : t' = t := by
    ext z
    rw [htval, ht]
  subst t'
  obtain ⟨w, ⟨hw, hres⟩, _⟩ := hT.existsUnique_residual hu ha hm
    (dense_parameter_on_tube hp ho ht') k
  refine ⟨U, hb, hU, t, ht', ht, w, ?_, hres⟩
  exact hw

end ComplexGeometry.LineCocycle
