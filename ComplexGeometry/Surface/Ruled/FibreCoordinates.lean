module

public import ComplexGeometry.Surface.Ruled.FibrePencil
public import ComplexGeometry.Manifold.Submersion.FibrePairDifferential
public import ComplexGeometry.Manifold.Chart.IdentifiedModels
public import ComplexGeometry.Manifold.Product.ComplexProductModel

/-!
# Passing from fibre coordinates to a local inverse on the total space
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable (hf : ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b})
    {q : M → RiemannSphere} (hc : ∀ (b : B) (i : RiemannSphere → M), IsEmbeddedRationalCurve E i →
        range i = p ⁻¹' {b} → Bijective (q ∘ i) ∧
        ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (q ∘ i) x))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [TopologicalSpace B]
  [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] in
include hf hc in
theorem bijective_of_rational_fibre_coordinates :
    Bijective (fun x ↦ (p x,q x)) := by
  constructor
  · intro x y h
    obtain ⟨i,hi,hr⟩ := hf (p x)
    have hxy : p x = p y := congrArg Prod.fst h
    obtain ⟨u,hu⟩ := hr.ge (show x ∈ p ⁻¹' {p x} from rfl)
    obtain ⟨v,hv⟩ := hr.ge (show y ∈ p ⁻¹' {p x} from hxy.symm)
    have he : (q ∘ i) u = (q ∘ i) v := by
      rw [comp_apply,comp_apply,hu,hv]
      exact congrArg Prod.snd h
    exact hu.symm.trans ((congrArg i ((hc _ i hi hr).1.1 he)).trans hv)
  · rintro ⟨b,z⟩
    obtain ⟨i,hi,hr⟩ := hf b
    obtain ⟨u,hu⟩ := (hc b i hi hr).1.2 z
    exact ⟨i u,Prod.ext (hr.le (mem_range_self u)) hu⟩

include hp hf hc in
theorem isLocalDiffeomorph_of_rational_fibre_coordinates
    (e : E ≃ₗ[ℂ] ℂ × ℂ) (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q) :
    IsLocalDiffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) ∞ (fun x ↦ (p x,q x)) := by
  intro x
  have hs : Surjective (mfderiv 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) (fun y ↦ (p y,q y)) x) := by
    obtain ⟨i,hi,hr⟩ := hf (p x)
    obtain ⟨u,hu⟩ := hr.ge (show x ∈ p ⁻¹' {p x} from rfl)
    have hl : Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (q ∘ i) u) :=
      LinearMap.injective_iff_surjective.mp ((hc _ i hi hr).2 u)
    have hs := surjective_mfderiv_pair_of_fibre hp hq hi.holomorphic
      (b := p x) (fun z ↦ hr.le (mem_range_self z)) u (hd _) hl
    have ha := (hp x).mdifferentiableAt (by simp)
    have hb := (hq x).mdifferentiableAt (by simp)
    rw [hu,mfderiv_prodMk hb ha] at hs
    rw [mfderiv_prodMk ha hb]
    rintro ⟨v,w⟩
    obtain ⟨a,ha⟩ := hs (w,v)
    exact ⟨a,Prod.ext (congrArg Prod.snd ha) (congrArg Prod.fst ha)⟩
  have hh := hp.prodMk hq
  let := productCharts ℂ ℂ B RiemannSphere
  let := isManifold_product (F := ℂ) (D := ℂ) (X := B) (B := RiemannSphere)
  rw [← modelWithCornersSelf_prod] at hs hh ⊢
  apply isLocalDiffeomorphAt_of_injective_mfderiv_models e.symm (Eventually.of_forall hh)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).mpr hs

end ComplexGeometry
