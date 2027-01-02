module

public import ComplexGeometry.Surface.LinePair.Modification.Difference
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Surface.Blowup.Canonical.Modification
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Blowup.DirectImage.Cohomology
import ComplexGeometry.Surface.Blowup.Transform.TransformDifference
import ComplexGeometry.Surface.Blowup.Transform.TransformIntersection
import ComplexGeometry.Surface.Contraction.Canonical

/-!
# Transforming a line bundle to square zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

namespace ComplexGeometry.SurfaceAnalysis
universe u
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι : Type u} (L : LineCocycle E X ι)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

variable [ConnectedSpace X]
theorem square_zero_transform (m : ℕ) (hsq : L.intersectionNumber (finrank_eq_two e) L = m) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : T2Space Y) (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
      (p : Y → X) (κ : Type u) (B : LineCocycle E Y κ),
      IsModificationOffFinite E p ∧
      structureEulerChar E Y = structureEulerChar E X ∧
      B.intersectionNumber (finrank_eq_two e) B = 0 ∧
      B.holomorphicEulerChar = L.holomorphicEulerChar - m ∧
      (B.power (-1)).holomorphicEulerChar = (L.power (-1)).holomorphicEulerChar := by
  induction m generalizing X ι with
  | zero =>
    exact ⟨X,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,id,ι,L,IsModificationOffFinite.id E X,rfl,by simpa using hsq,
      by simp,rfl⟩
  | succ m ih =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    let A := transformLine e x L 1
    have hq : A.intersectionNumber (finrank_eq_two e) A = m := by
      rw [show A = transformLine e x L 1 from rfl,intersectionNumber_transformLine,hsq]
      omega
    have hA : A.holomorphicEulerChar = L.holomorphicEulerChar - 1 := by
      have h1 := holomorphicEulerChar_transformLine_eq e x L 1
      change 2 * A.holomorphicEulerChar = _ at h1
      norm_num at h1
      omega
    have hB : (A.power (-1)).holomorphicEulerChar =
        (L.power (-1)).holomorphicEulerChar := by
      have hd := pairDefect_transform e x L 1
      change pairDefect (finrank_eq_two e) A = _ at hd
      rw [pairDefect,pairDefect,hq,hA,hsq,structureEulerChar_eq] at hd
      omega
    obtain ⟨Y,t,c,t₂,hm,hc,hconn,p,κ,B,hp,ho,hz,h1,h2⟩ := ih A hq
    exact ⟨Y,t,c,t₂,hm,hc,hconn,blowdown e x ∘ p,κ,B,(isModificationOffFinite e x).comp hp,
      ho.trans (structureEulerChar_eq e x),hz,by omega,h2.trans hB⟩

end ComplexGeometry.SurfaceAnalysis
