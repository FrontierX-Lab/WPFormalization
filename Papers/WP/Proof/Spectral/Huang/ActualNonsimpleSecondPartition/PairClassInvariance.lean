import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairRepresentatives

/-! Native intersection and simplicity depend only on the actual
unoriented primitive classes. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.NSSecond

open Set
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BasedCarrier WP.V5.Local.FullWordCut
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped UpperHalfPlane MatrixGroups

theorem hasSimpleWaistTrace_inv (Γ : SurfaceGroup) (a : PSL2) :
    hasSimpleWaistTrace Γ a⁻¹ ↔ hasSimpleWaistTrace Γ a := by
  have hInv (g : PSL2) :
      (axisSet a⁻¹ ∩ axisSet (g*a⁻¹*g⁻¹)).Nonempty ↔
        (axisSet a ∩ axisSet (g*a*g⁻¹)).Nonempty := by
    rw [axisSet_inv,show g*a⁻¹*g⁻¹ = (g*a*g⁻¹)⁻¹ by group,axisSet_inv]
  constructor
  · intro h g hg hp
    obtain ⟨n,hn⟩ := h g hg ((hInv g).mpr hp)
    exact ⟨-n,by simpa only [inv_zpow,zpow_neg] using hn⟩
  · intro h g hg hp
    obtain ⟨n,hn⟩ := h g hg ((hInv g).mp hp)
    exact ⟨-n,by simpa only [inv_zpow,zpow_neg,inv_inv] using hn⟩

private theorem simpleWaist_conjugation_forward {Γ : SurfaceGroup} (d : Deck Γ) {a : PSL2}
    (h : hasSimpleWaistTrace Γ a) : hasSimpleWaistTrace Γ ((d:PSL2)*a*(d:PSL2)⁻¹) := by
  let C := (d:PSL2)
  intro g hg hMeet
  let b := C⁻¹*g*C
  have hb : b ∈ Γ.val.group :=
    Γ.val.group.mul_mem (Γ.val.group.mul_mem (Γ.val.group.inv_mem d.property) hg) d.property
  have hEq : g*(C*a*C⁻¹)*g⁻¹ = C*(b*a*b⁻¹)*C⁻¹ := by dsimp only [b]; group
  change (axisSet (C*a*C⁻¹) ∩ axisSet (g*(C*a*C⁻¹)*g⁻¹)).Nonempty at hMeet
  rw [hEq, axisSet_conjugate, axisSet_conjugate,
    ← Set.image_inter (isometry_smul ℍ C).injective] at hMeet
  obtain ⟨n,hn⟩ := h b hb (Set.image_nonempty.mp hMeet)
  refine ⟨n,?_⟩
  calc
    g = C*b*C⁻¹ := by dsimp only [b]; group
    _ = C*a^n*C⁻¹ := by rw [hn]
    _ = (C*a*C⁻¹)^n := by simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj C) a n

theorem hasSimpleWaistTrace_of_conjugateOrInverse {Γ : SurfaceGroup} {a b : Deck Γ}
    (h : pslConjugateOrInverse a b) :
    hasSimpleWaistTrace Γ b ↔ hasSimpleWaistTrace Γ a := by
  have forward {a b : Deck Γ} (h : pslConjugateOrInverse a b)
      (ha : hasSimpleWaistTrace Γ a) : hasSimpleWaistTrace Γ b := by
    obtain ⟨d,hr|hr⟩ := h
    · rw [hr]
      exact simpleWaist_conjugation_forward d ha
    · rw [hr]
      exact simpleWaist_conjugation_forward d ((hasSimpleWaistTrace_inv Γ a).mpr ha)
  exact ⟨forward (WP.V5.ReindexedCut.pslConjugate_symm h),forward h⟩

/-- The Borel axis intersection is exactly the intersection of the two
images in the same physical quotient. This includes equal images. -/
theorem pairAxesMeet_iff_pslAxisTrace {Γ : SurfaceGroup} (a b : PSLAxis Γ) :
    pairAxesMeet Γ a.deck b.deck ↔ (pslAxisTrace Γ a ∩ pslAxisTrace Γ b).Nonempty := by
  have ha := axisSet_eq_range (a.deck : PSL2) a.axis a.isometry a.period a.period_pos a.translates
  have hb := axisSet_eq_range (b.deck : PSL2) b.axis b.isometry b.period b.period_pos b.translates
  constructor
  · rintro ⟨d,hd,z,hza,hzb⟩
    rw [ha] at hza
    rw [axisSet_conjugate,hb] at hzb
    obtain ⟨w,hw,rfl⟩ := hzb
    exact ⟨projection Γ (d • w),⟨d • w,hza,rfl⟩,⟨w,hw,(projection_smul Γ ⟨d,hd⟩ w).symm⟩⟩
  · rintro ⟨p,⟨z,hz,hzp⟩,⟨w,hw,hwp⟩⟩
    obtain ⟨d,hd⟩ := (projection_eq_iff Γ w z).mp (hwp.trans hzp.symm)
    refine ⟨d.val,d.property,z,?_⟩
    rw [axisSet_conjugate,ha,hb]
    exact ⟨hz,⟨w,hw,hd⟩⟩

theorem pslAxisTrace_eq_of_conjugateOrInverse {Γ : SurfaceGroup} (a b : PSLAxis Γ)
    (h : pslConjugateOrInverse a.deck b.deck) :
    pslAxisTrace Γ a = pslAxisTrace Γ b := by
  obtain ⟨d,hd⟩ := conjugateOrInverse_axisSet Γ a b h
  rw [axisSet_eq_range _ _ b.isometry _ b.period_pos b.translates,
    axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates] at hd
  unfold pslAxisTrace
  rw [hd,Set.image_image]
  have he : (fun z : ℍ => projection Γ ((d:PSL2) • z)) = projection Γ :=
    funext (projection_smul Γ d)
  rw [he]

end WP.V5.NSSecond
