module

public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import ComplexGeometry.LineBundle.Section.Ratio

/-!
# Natural powers of a local section in the stalk frame
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Opposite Oka.Transfer holomorphicGerms

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {U : Opens X}
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- Taking a natural power commutes with the preferred coefficient
trivialization at every point of the domain of a local section. -/
theorem stalkEquiv_powSectionOn (hx : x ∈ U) (a : K.sectionsOn U) (n : ℕ) :
    (K.power n).stalkEquiv x
      (moduleGerm (K.power n).moduleSheaf hx ((K.restrict U).powSection a n)) =
      (K.stalkEquiv x (moduleGerm K.moduleSheaf hx a)) ^ n := by
  obtain ⟨f,hf,h⟩ := exists_representsCoeff (moduleGerm K.moduleSheaf hx a)
  obtain ⟨g,hg,h'⟩ := exists_representsCoeff
    (moduleGerm (K.power n).moduleSheaf hx ((K.restrict U).powSection a n))
  change stalkCoeff _ = stalkCoeff _ ^ n
  rw [h.stalkCoeff_eq hf,h'.stalkCoeff_eq hg]
  obtain ⟨V,hv,v,ha,hv'⟩ := h
  obtain ⟨W,hw,w,hb,hw'⟩ := h'
  obtain ⟨D,hd,i,j,he⟩ := moduleGerm_eq ha
  obtain ⟨P,hp,k,l,he'⟩ := moduleGerm_eq hb
  apply Subtype.ext
  change (↑g : Germ (𝓝 x) ℂ) = (↑f : Germ (𝓝 x) ℂ) ^ n
  rw [← Germ.coe_pow]
  apply Germ.coe_eq.mpr
  filter_upwards [D.isOpen.mem_nhds hd,P.isOpen.mem_nhds hp] with y hy hz
  have h₁ : v.val ⟨y,i hy⟩ = a.val ⟨y,j hy⟩ :=
    congrArg (fun z : K.sectionsOn D ↦ z.val ⟨y,hy⟩) he
  have h₂ : w.val ⟨y,k hz⟩ = a.val ⟨y,l hz⟩ ^ n :=
    congrArg (fun z : (K.power n).sectionsOn P ↦ z.val ⟨y,hz⟩) he'
  change g y = f y ^ n
  rw [hw' ⟨y,k hz⟩,hv' ⟨y,i hy⟩,h₁,h₂,mul_pow]
  simp only [power,zpow_natCast]

end ComplexGeometry.LineCocycle
