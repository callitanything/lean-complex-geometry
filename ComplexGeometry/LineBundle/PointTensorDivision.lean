module

public import ComplexGeometry.LineBundle.TensorAdjoint
public import ComplexGeometry.LineBundle.PointSection

/-!
# Division by sections defining two distinct points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {B : Type} {ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ} {b c : B} {s t : L.sections} [ConnectedSpace B]

theorem IsPointSection.exists_tensor_quotient (hs : IsPointSection s b)
    {r : (L.tensor K).sections} (hr : r.val b = 0) :
    ∃ u : K.sections, L.tensorSections K s u = r := by
  obtain ⟨a,ha⟩ := (hs.dividesSection_iff r).mpr hr
  obtain ⟨u,rfl⟩ := (L.tensorHomInsertion K).sectionsEquiv.surjective a
  refine ⟨u,?_⟩
  rw [← ha]
  apply Subtype.ext
  funext x
  rw [Hom.mapSections_apply,Iso.sectionsEquiv_apply,tensorHomInsertion_apply,one_mul,mul_comm]
  rfl

theorem IsPointSection.exists_two_point_quotient (hs : IsPointSection s b)
    (ht : IsPointSection t c) (hne : b ≠ c)
    {r : (L.tensor (L.tensor K)).sections} (hb : r.val b = 0) (hc : r.val c = 0) :
    ∃ u : K.sections, L.tensorSections (L.tensor K) s (L.tensorSections K t u) = r := by
  obtain ⟨v,rfl⟩ := hs.exists_tensor_quotient hb
  have hz : v.val c = 0 := (mul_eq_zero.mp (show s.val c * v.val c = 0 from hc)).resolve_left
    (hs.away c hne.symm)
  obtain ⟨u,rfl⟩ := ht.exists_tensor_quotient hz
  exact ⟨u,rfl⟩

end LineCocycle

end ComplexGeometry
