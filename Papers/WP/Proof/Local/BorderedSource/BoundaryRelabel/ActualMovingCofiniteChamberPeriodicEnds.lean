import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCofiniteChamberPeriodicEnds

/-! Positive affine arclength transport on the original retained walls
reads the changing boundary lengths of an actual mixed marked chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier
open WP.V5.Stage1.CoherentLift

variable {R Γ Λ : CofiniteSurfaceGroup} {n m : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (A : Fin m → PSLAxis Γ.val) (B : Fin m → PSLAxis Λ.val)
  (v : Vertex Γ.val A) (w : Vertex Λ.val B)
  (ρ : BorderedWP.MarkedRepresentation P L)
  (hGroup : ρ.val.hom.range = Deck (componentSurface Γ.val A v))
  (E : Deck Γ.val ≃* Deck Λ.val)

local notation "emb" => actualCoarseChamberDeckEmbedding A v ρ hGroup
local notation "sig" => transportedCoarseChamberRepresentation A v ρ hGroup E

set_option maxHeartbeats 1100000 in
-- The source and target arclength parameters use different positive periods on the same word.
/-- The original retained chamber has the transported actual marking
and the exact new lengths read from its labelled physical walls. -/
theorem original_moving_mixed_cofinite_chamber_retains_admissibility
    (L' : Fin n → ℝ) (hNonnegative : ∀ i, 0 ≤ L' i) (hZero : ∀ i, L' i = 0 ↔ L i = 0)
    (hA : IsSimpleCut Γ.val A) (hB : IsSimpleCut Λ.val B)
    (hStab : (componentStabilizer Γ.val A v).map E.toMonoidHom = componentStabilizer Λ.val B w)
    (H : ℍ ≃ₜ ℍ) (hH : IsotopicToIdentity H)
    (hAct : ∀ d : Deck Γ.val, ∀ z : ℍ, H ((d : PSL2) • z) = (E d : PSL2) • H z)
    (hC : H '' componentRegion Γ.val A v = componentRegion Λ.val B w)
    (hCusp : ∀ d : Deck Γ.val, IsParabolicPSL (d : PSL2) ↔ IsParabolicPSL (E d : PSL2))
    (k : Fin m → ℝ) (hk : ∀ j, 0 < k j)
    (hArc : ∀ (j : Fin m) (x y : ℍ), x ∈ range (A j).axis → y ∈ range (A j).axis →
      dist (H x) (H y) = k j * dist x y)
    (hLabels : ∀ i : Fin n, 0 < L i → ∃ (j : Fin m) (d : Deck Γ.val),
      axisSet (ρ.val.hom (P.generator i)) ⊆ (fun x : ℍ => (d : PSL2) • x) '' range (A j).axis ∧
        L' i = k j * L i) :
    BorderedWP.MixedAdmissible P L' sig := by
  apply original_moving_mixed_admissibility_under_cofinite_chamber_transport A B v w ρ hGroup E
    L' hNonnegative hZero hA hB hStab H hH hAct hC hCusp
  intro i hi'
  have hi : 0 < L i := lt_of_le_of_ne (ρ.property.nonnegative i) (fun he =>
    (ne_of_gt hi') ((hZero i).mpr he.symm))
  let p := P.generator i
  obtain ⟨a,hA',t,ht,hMove⟩ := ρ.property.boundary_axial i hi
  have hSet : axisSet (ρ.val.hom p) = range a := axisSet_eq_range _ _ hA' _ ht hMove
  obtain ⟨j,d,hWall,hLen⟩ := hLabels i hi
  rw [show P.generator i = p by rfl,hSet] at hWall
  have hDist (r s : ℝ) : dist (H (a r)) (H (a s)) = k j * dist r s := by
    obtain ⟨x,hx,hr⟩ := hWall (mem_range_self r)
    obtain ⟨y,hy,hs⟩ := hWall (mem_range_self s)
    change (d : PSL2) • x = a r at hr
    change (d : PSL2) • y = a s at hs
    calc
      _ = dist (H x) (H y) := by
        rw [← hr,← hs,hAct,hAct,(isometry_smul ℍ (E d : PSL2)).dist_eq]
      _ = k j * dist x y := hArc j x y hx hy
      _ = k j * dist r s := by
        rw [← (isometry_smul ℍ (d : PSL2)).dist_eq x y,hr,hs,hA'.dist_eq]
  let b (s : ℝ) := H (a (s / k j))
  have hb : Isometry b := by
    apply Isometry.of_dist_eq
    intro r s
    change dist (H (a (r / k j))) (H (a (s / k j))) = dist r s
    rw [hDist,Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos (hk j)]
    field_simp [(hk j).ne']
  have ht' : 0 < k j * t := mul_pos (hk j) ht
  have hStep (s : ℝ) : ((sig).hom p) • b s = b (s + k j * t) := by
    have hAdd : (s + k j * t) / k j = s / k j + t := by
      field_simp [(hk j).ne']
    change (E (emb p) : PSL2) • H (a (s / k j)) = H (a ((s + k j * t) / k j))
    rw [hAdd,← hAct]
    exact congrArg H (hMove (s / k j))
  have hNew : axisSet ((sig).hom p) = range b := axisSet_eq_range _ _ hb _ ht' hStep
  refine ⟨⟨b,hb,k j * t,ht',hStep⟩,?_,?_⟩
  · have hOld : t = L i := (psl_period_eq_translationLength _ a hA' t ht hMove).trans
      (ρ.property.boundary_length i hi)
    change physicalLength ((sig).hom p) = L' i
    exact (psl_period_eq_translationLength _ b hb (k j * t) ht' hStep).symm.trans
      (by rw [hLen,hOld])
  · change H '' axisSet (ρ.val.hom p) = axisSet ((sig).hom p)
    rw [hSet,hNew]
    have hSurj : Surjective (fun s : ℝ => s / k j) := fun r =>
      ⟨r * k j,mul_div_cancel_right₀ r (hk j).ne'⟩
    change H '' range a = range ((H ∘ a) ∘ (fun s : ℝ => s / k j))
    rw [range_comp,hSurj.range_eq,image_univ,range_comp]

end WP.V5.BoundaryRelabelProposal
