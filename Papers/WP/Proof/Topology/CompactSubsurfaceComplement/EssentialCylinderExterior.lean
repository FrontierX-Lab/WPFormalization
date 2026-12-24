import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.EssentialCylinderCoordinates
import Papers.WP.Proof.Topology.Annulus.PrimitiveTransport

/-! A nonempty whole side with the literal attaching circle becomes an
actual closed relative half-cylinder in its complete cyclic quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

private def cylinderFlip : (ℝ × LoopCircle) ≃ₜ (ℝ × LoopCircle) :=
  let N : ℝ ≃ₜ ℝ :=
    { toFun := Neg.neg
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  N.prodCongr (Homeomorph.refl LoopCircle)

private theorem cylinderFlip_negative :
    cylinderFlip '' {p : ℝ × LoopCircle | 0 < p.1} = {p | p.1 < 0} := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact neg_lt_zero.mpr (show 0 < z.1 from hz)
  · intro h
    exact ⟨(-p.1,p.2),neg_pos.mpr (show p.1 < 0 from h),Prod.ext (neg_neg _) rfl⟩

private theorem cylinderFlip_zero :
    cylinderFlip '' {p : ℝ × LoopCircle | p.1 = 0} = {p | p.1 = 0} := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    change -z.1 = 0
    rwa [neg_eq_zero]
  · intro h
    exact ⟨(-p.1,p.2),neg_eq_zero.mpr (show p.1 = 0 from h),Prod.ext (neg_neg _) rfl⟩

/-- A genuine open connected cylinder region with the entire essential
attaching circle as closure minus region is one full side of that circle. -/
theorem relativeCusp_of_whole_essential_cylinder_side {X : Type} [TopologicalSpace X]
    (P : X ≃ₜ PuncturedPlane) (f : ClosedLoop X) (hf : f.Simple) (he : basedClass f ≠ 1)
    (V : Set X) (hV : IsOpen V) (hConn : IsConnected V) (hAttach : closure V \ V = f.trace) :
    RelativeCusp V f.trace := by
  let f₀ := mapLoop (homeomorphMap P) f
  obtain ⟨E₀,hE₀⟩ := exists_essential_cylinder_coordinates f₀
    (mapLoop_homeomorph_simple P f hf) (mapLoop_homeomorph_essential P f he)
  let E := P.trans E₀
  let W := E '' V
  let L : Set (ℝ × LoopCircle) := {p | p.1 = 0}
  let A : Set (ℝ × LoopCircle) := {p | p.1 < 0}
  let B : Set (ℝ × LoopCircle) := {p | 0 < p.1}
  have hL : E '' f.trace = L := by
    change (E₀ ∘ P) '' f.trace = _
    rw [image_comp]
    apply Eq.trans _ hE₀
    congr 1
    change P '' range f.map = range (P ∘ f.map)
    exact (range_comp _ _).symm
  have hW : IsOpen W := E.isOpenMap _ hV
  have hWConn : IsConnected W := hConn.image E E.continuous.continuousOn
  have hAtt : closure W \ W = L := by
    rw [←E.image_closure,←image_sdiff E.injective,hAttach,hL]
  have hPart : A ∪ B = Lᶜ := by
    ext p
    change p.1 < 0 ∨ 0 < p.1 ↔ p.1 ≠ 0
    exact ⟨fun h => h.elim ne_of_lt (Ne.symm ∘ ne_of_lt),lt_or_gt_of_ne⟩
  have hWL : W ⊆ Lᶜ := fun _ hp => by rw [←hAtt]; exact fun hl => hl.2 hp
  have hWA : IsOpen A := isOpen_Iio.preimage continuous_fst
  have hWB : IsOpen B := isOpen_Ioi.preimage continuous_fst
  have hAB : Disjoint A B := disjoint_left.mpr fun p h₁ h₂ =>
    not_lt_of_gt (show p.1 < 0 from h₁) (show 0 < p.1 from h₂)
  have hChoice := hWConn.isPreconnected.subset_or_subset hWA hWB hAB (hPart.symm ▸ hWL)
  let : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : PathConnectedSpace LoopCircle :=
    (show Surjective (Quot.mk loopCircleEndpoint) from Quot.exists_rep).pathConnectedSpace continuous_quot_mk
  have hFull (S : Set (ℝ × LoopCircle)) (hS : IsPreconnected S) (hSL : S ⊆ Lᶜ) (hWS : W ⊆ S) :
      W = S := by
    have hCov : S ⊆ W ∪ (closure W)ᶜ := by
      intro p hp
      by_cases h : p ∈ W
      · exact Or.inl h
      · exact Or.inr (fun hpCl => hSL hp (hAtt ▸ ⟨hpCl,h⟩))
    refine hWS.antisymm ((hS.subset_or_subset hW isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hCov).resolve_right ?_)
    intro hOut
    obtain ⟨x,hx⟩ := hWConn.nonempty
    exact hOut (hWS hx) (subset_closure hx)
  have hChoice' : RelativeCusp W L := by
    rcases hChoice with h | h
    · have hA : IsPreconnected A := by
        have hd : A = Iio (0 : ℝ) ×ˢ (univ : Set LoopCircle) := by ext p; simp [A]
        rw [hd]
        exact (convex_Iio (0 : ℝ)).isPreconnected.prod isPreconnected_univ
      rw [hFull A hA (hPart ▸ subset_union_left) h]
      change RelativeCusp {p : ℝ × LoopCircle | p.1 < 0} {p : ℝ × LoopCircle | p.1 = 0}
      rw [←cylinderFlip_negative,←cylinderFlip_zero]
      exact relativeCusp_image_homeomorph cylinderFlip _ _ positive_cylinder_relativeCusp
    · have hB : IsPreconnected B := by
        have hd : B = Ioi (0 : ℝ) ×ˢ (univ : Set LoopCircle) := by ext p; simp [B]
        rw [hd]
        exact (convex_Ioi (0 : ℝ)).isPreconnected.prod isPreconnected_univ
      rw [hFull B hB (hPart ▸ subset_union_right) h]
      exact positive_cylinder_relativeCusp
  have h := relativeCusp_image_homeomorph E.symm W L hChoice'
  have hVRestore : E.symm '' W = V := E.symm_image_image V
  have hLRestore : E.symm '' L = f.trace := hL ▸ (show E.symm '' (E '' f.trace) = f.trace from
    E.symm_image_image f.trace)
  rw [hVRestore,hLRestore] at h
  exact h

end WP.V5.Stage1.SupportRelativeCandidate
