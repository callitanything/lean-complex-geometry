module

public import ComplexGeometry.Sheaf.StructureResolution.PrincipalPartLift
import ComplexGeometry.Curve.Residue.ScalarFormResidue
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Basic

/-!
# A single differential for two systems of principal parts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {J Q : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}

local notation "OX" => SheafOfModules.unit (holomorphicStructureSheaf E X)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {f : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ J} [Mono f]
  {g : J ⟶ Q} {q : ∀ y, moduleStalk Q y}
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {i : C → X} {a b : C → ℂ} {x' : C}
  {ι κ : Type*} {L : LineCocycle ℂ C ι} {K : LineCocycle ℂ C κ}
  {s : L.sections} {t : K.sections}

open TauCeti.RiemannSurface LineCocycle

/-- Prescribed numerators on a curve represented using one family of
quotient germs on the ambient manifold. -/
def RepresentsPrincipalParts (f : OX ⟶ J) [Mono f] (g : J ⟶ Q)
    (q : ∀ y, moduleStalk Q y) (i : C → X) (s : L.sections) (a : C → ℂ) : Prop :=
  ∃ u : C → ℂ, ∀ z, RepresentsPrincipalPartAt (F := ℂ) f g q i u
    (L.coeff s.val (L.indexAt z)) (a z) z

theorem RepresentsPrincipalParts.exists_differential_sub
    {h : f ≫ g = 0} (hsq : (ShortComplex.mk f g h).Exact)
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
    (ha : RepresentsPrincipalParts f g q i s a) (hb : RepresentsPrincipalParts f g q i t b)
    (hs : ∀ z, s.val z = 0 → sectionDifferential s z 1 ≠ 0)
    (ht : ∀ z, t.val z = 0 → sectionDifferential t z 1 ≠ 0)
    (η : (canonicalLine ℂ C).sections) :
    ∃ ξ : OneForm C, (∀ z, s.val z ≠ 0 → t.val z ≠ 0 → ξ.HolomorphicAt z) ∧
      ∀ z, ξ.residue z = (if s.val z = 0 then η.val z * a z / sectionDifferential s z 1 else 0) -
        (if t.val z = 0 then η.val z * b z / sectionDifferential t z 1 else 0) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨scalarForm η (fun y ↦ u y - v y),?_,?_⟩
  · intro z hsz htz
    obtain ⟨r,l,k,hr,hl,hk,_,_,he⟩ :=
      RepresentsPrincipalPartAt.sub hsq hi.contMDiffAt (hu z) (hv z)
    have hd := L.mem_sections_iff_at_index.mp s.property z
    have ht' := K.mem_sections_iff_at_index.mp t.property z
    have hd0 : L.coeff s.val (L.indexAt z) z ≠ 0 := by rwa [coeff_indexAt]
    have ht0 : K.coeff t.val (K.indexAt z) z ≠ 0 := by rwa [coeff_indexAt]
    apply scalarForm_holomorphicAt
    apply (((hr.div₀ hd hd0).sub (hl.div₀ ht' ht0)).sub hk).congr_of_eventuallyEq
    filter_upwards [he,hd.continuousAt.eventually_ne hd0,ht'.continuousAt.eventually_ne ht0]
      with y hy hy' hy''
    exact hy hy' hy''
  · intro z
    obtain ⟨r,l,k,hr,hl,hk,har,hbl,he⟩ :=
      RepresentsPrincipalPartAt.sub hsq hi.contMDiffAt (hu z) (hv z)
    rw [scalarForm_residue_sub η (hs z) (ht z) hr hl hk he]
    rw [coeff_indexAt] at har hbl
    congr 1
    · split_ifs with h₁
      · rw [har h₁]
      · rfl
    · split_ifs with h₂
      · rw [hbl h₂]
      · rfl

end ComplexGeometry
