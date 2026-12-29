module

public import ComplexGeometry.Surface.Elliptic.RegularFibre
public import ComplexGeometry.Surface.MinimalModel.Cohomology
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Fibration.Connected.GeneralFibres

/-!
# Elliptic fibrations pulled back along point blowdowns
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X Y B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {n : ℕ} {π : X → Y} {p : Y → B}

theorem IsBlowdownSequence.arithmeticGenus_fibre_eq (hπ : IsBlowdownSequence E n π)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (hb : ∃ y, p y ≠ b) :
    arithmeticGenus (fibreDivisorSection (hp.comp hπ.holomorphic) b) =
      arithmeticGenus (fibreDivisorSection hp b) := by
  have := hπ.surjective.compactSpace hπ.holomorphic.continuous
  have : PreconnectedSpace Y := preconnectedSpace_iff_univ.mpr
    (hπ.surjective.range_eq ▸ isPreconnected_range hπ.holomorphic.continuous)
  have hx : ∃ x, p (π x) ≠ b := by
    obtain ⟨y,hy⟩ := hb
    obtain ⟨x,rfl⟩ := hπ.surjective y
    exact ⟨x,hy⟩
  rw [arithmeticGenus_eq (dense_fibreDivisorSection _ b hx),
    arithmeticGenus_eq (dense_fibreDivisorSection hp b hb), hπ.structureEulerChar_eq]
  exact congrArg (_ + ·) (hπ.holomorphicEulerChar_eq
    (((CurveDivisor.line (CurveDivisor.point b)).pullback hp).power (-1)))

/-- The fibres over the images of blow-up centres need not be regular.
One connected regular fibre away from these images suffices. -/
theorem IsEllipticFibration.comp_blowdownSequence [PreconnectedSpace B] (h : IsEllipticFibration E p)
    (hπ : IsBlowdownSequence E n π) : IsEllipticFibration E (p ∘ π) := by
  have := h.nonempty
  let := infinite_curve B
  have hp := h.holomorphic.comp hπ.holomorphic
  have hpr := hp.continuous.isProperMap
  obtain ⟨S,σ,hS,hσ,hr,hl,_⟩ := hπ.isModificationOffFinite.inverse
  obtain ⟨b,hb,hd⟩ := (dense_regularValues_curve_of_isClosedMap hp hpr.isClosedMap).inter_open_nonempty
    (p '' S)ᶜ (hS.image p).isClosed.isOpen_compl (hS.image p).exists_notMem
  have hs : p ⁻¹' {b} ⊆ Sᶜ := fun y hy hy' ↦ hb ⟨y,hy',hy⟩
  have he : (p ∘ π) ⁻¹' {b} = σ '' (p ⁻¹' {b}) := by
    ext x
    exact ⟨fun hx ↦ ⟨π x,hx,hl x (hs hx)⟩, by
      rintro ⟨y,hy,rfl⟩
      simpa only [preimage_comp,mem_preimage,hr y (hs hy)] using hy⟩
  have hc : IsConnected ((p ∘ π) ⁻¹' {b}) := he.symm ▸
    (h.connected b).image σ (hσ.contMDiffOn.continuousOn.mono hs)
  obtain ⟨e,_⟩ := h.regular_genus
  apply IsEllipticFibration.of_regularFibre hp hpr e b hd hc
  obtain ⟨c,hc'⟩ := exists_ne b
  obtain ⟨y,rfl⟩ := h.surjective c
  have : PreconnectedSpace Y := preconnectedSpace_iff_univ.mpr
    (hπ.surjective.range_eq ▸ isPreconnected_range hπ.holomorphic.continuous)
  have hg := (hπ.arithmeticGenus_fibre_eq h.holomorphic b ⟨y,hc'⟩).trans (h.arithmeticGenus_eq_one b)
  rw [arithmeticGenus_fibre_of_one_regularFibre hp b hpr e b hd hc] at hg
  exact_mod_cast hg

end ComplexGeometry
