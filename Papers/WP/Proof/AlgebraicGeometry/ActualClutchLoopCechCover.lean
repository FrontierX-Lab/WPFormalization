import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopCech
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopGeometry

/-! A finite affine Čech cover with exactly one member through the pinched point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

local notation "D" => (P.f.equalizer P.l)
local notation "p" => Spec.algebraMap D P.ring
local notation "z" => actualPinchOriginResidue P.f P.l

theorem adapted [IsProper q] :
    ∃ (m : ℕ) (U : Fin m → P.Y.Opens), iSup U = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
      ∀ r (s : Tuple m r), sectionOpen U s = P.j.opensRange ∨ P.origin ∉ sectionOpen U s := by
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let _ : IsNoetherian X := ⟨⟩
  let _ : CompactSpace ↥P.V.toScheme := isCompact_iff_compactSpace.mp
    (NoetherianSpace.isCompact (P.V : Set X))
  let C := P.V.toScheme.affineCover.finiteSubcover
  let m := Fintype.card C.I₀
  let e : Fin m ≃ C.I₀ := (Fintype.equivFin _).symm
  let U : Fin (m + 1) → P.Y.Opens := Fin.cons P.j.opensRange
    (fun i => (C.f (e i) ≫ P.w).opensRange)
  have h₀ : U 0 = P.j.opensRange := rfl
  have h₁ (i : Fin m) : U i.succ = (C.f (e i) ≫ P.w).opensRange := by
    simp only [U,Fin.cons_succ]
  refine ⟨m + 1,U,?_,?_,?_⟩
  · apply top_unique
    intro y _
    rcases P.covers.symm.le (Set.mem_univ y) with hj|⟨x,rfl⟩
    · exact Opens.mem_iSup.mpr ⟨0,hj⟩
    obtain ⟨i,t,ht⟩ := C.exists_eq x
    obtain ⟨b,rfl⟩ := e.surjective i
    refine Opens.mem_iSup.mpr ⟨b.succ,?_⟩
    rw [h₁]
    exact ⟨t,congrArg P.w ht⟩
  · intro i
    refine Fin.cases (isAffineOpen_opensRange P.j) ?_ i
    intro b
    rw [h₁]
    let _ : IsAffine (C.X (e b)) := by dsimp [C]; infer_instance
    exact isAffineOpen_opensRange _
  intro r s
  by_cases h : ∀ i, s.val i = 0
  · left
    simp only [sectionOpen,h,h₀,iInf_const]
  right
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨b,hb⟩ := Fin.exists_succ_eq_of_ne_zero hi
  intro hx
  have hv : P.origin ∈ U (s.val i) := iInf_le (fun j => U (s.val j)) i hx
  rw [← hb,h₁] at hv
  obtain ⟨t,ht⟩ := hv
  exact ((P.mem_off _).mp ⟨C.f (e b) t,ht⟩) rfl

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
