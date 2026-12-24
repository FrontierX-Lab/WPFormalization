import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalClosedCyclicMeridians
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualChartedMeridianDeletion

/-! Finite actual cyclic crossing elimination stops at one original
meridian crossing and records the original open strip. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

namespace WP.Spectral.RelativeGeodesic

/-- A positively oriented original lift must hit the actual cyclic
meridian during its written unit period. -/
theorem actual_fermi_cyclic_period_contact_nonempty
    (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (s : ℝ)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hDeck : ∀ t, q (t+1) = γ • q t) :
    let P := conjugator γ hγ
    let πK := OrbitSurface.projection (Subgroup.zpowers γ)
    let rail (r : ℝ) := πK (P • fermiPoint r s)
    (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range rail).Nonempty := by
  let P := conjugator γ hγ
  let L := translationLength γ
  let πK := OrbitSurface.projection (Subgroup.zpowers γ)
  let θ (t : ℝ) := (originalFermiSecantChart P (q t)).re
  let rail (r : ℝ) := πK (P • fermiPoint r s)
  change (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range rail).Nonempty
  have hMem (t : ℝ) : πK (q t) ∈ range rail ↔ ∃ n : ℤ, θ t = s+(n : ℝ)*L :=
    actual_fermi_cyclic_meridian_mem_iff γ hγ s (q t)
  by_cases hStart : πK (q 0) ∈ range rail
  · exact ⟨0,⟨le_rfl,zero_lt_one⟩,hStart⟩
  have hθ : Continuous θ := Complex.continuous_re.comp
    ((originalFermiSecantChart_contDiff_curve P q hq).continuous)
  have hStep : θ (0+1) = θ 0+L := congrArg Complex.re
    (original_fermi_secant_chart_periodic_lift_step γ hγ q hDeck 0)
  obtain ⟨t,ht,n,hn⟩ := exists_crossing_of_positive_original_angular_period
    θ hθ (translationLength_pos γ hγ) hStep (fun n he => hStart ((hMem 0).mpr ⟨n,he⟩))
  exact ⟨t,⟨ht.1.le,by simpa only [zero_add] using ht.2⟩,(hMem t).mpr ⟨n,hn⟩⟩

/-- The unique actual contact leaves the original open lift in the
physical strip between its two consecutive genuine deck translates. -/
theorem actual_fermi_original_open_strip_of_one_cyclic_contact
    (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (s : ℝ)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hDeck : ∀ t, q (t+1) = γ • q t) :
    let P := conjugator γ hγ
    let L := translationLength γ
    let θ (t : ℝ) := (originalFermiSecantChart P (q t)).re
    let πK := OrbitSurface.projection (Subgroup.zpowers γ)
    let rail (r : ℝ) := πK (P • fermiPoint r s)
    let E := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range rail
    E.ncard = 1 → ∃ t ∈ Ico (0 : ℝ) 1, ∃ n : ℤ,
      E = {t} ∧ θ t = s+(n : ℝ)*L ∧ θ (t+1) = s+(n : ℝ)*L+L ∧
      MapsTo θ (Ioo t (t+1)) (Ioo (s+(n : ℝ)*L) (s+(n : ℝ)*L+L)) := by
  let P := conjugator γ hγ
  let L := translationLength γ
  let θ (t : ℝ) := (originalFermiSecantChart P (q t)).re
  let K := Subgroup.zpowers γ
  let πK := OrbitSurface.projection K
  let rail (r : ℝ) := πK (P • fermiPoint r s)
  let E := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range rail
  change E.ncard = 1 → _
  intro hOne
  obtain ⟨t,htE⟩ := ncard_eq_one.mp hOne
  have ht : t ∈ E := htE.symm ▸ mem_singleton t
  have hMem (r : ℝ) : πK (q r) ∈ range rail ↔ ∃ n : ℤ, θ r = s+(n : ℝ)*L :=
    actual_fermi_cyclic_meridian_mem_iff γ hγ s (q r)
  obtain ⟨n,hn⟩ := (hMem t).mp ht.2
  have hStep (x : ℝ) : θ (x+1) = θ x+L := congrArg Complex.re
    (original_fermi_secant_chart_periodic_lift_step γ hγ q hDeck x)
  have hn' : θ (t+1) = s+(n : ℝ)*L+L := (hStep t).trans (congrArg (· + L) hn)
  have hθ : Continuous θ := Complex.continuous_re.comp
    ((originalFermiSecantChart_contDiff_curve P q hq).continuous)
  have hNone (x : ℝ) (hx : x ∈ Ioo t (t+1)) : πK (q x) ∉ range rail := by
    intro hc
    by_cases hlt : x < 1
    · have hxE : x ∈ E := ⟨⟨ht.1.1.trans hx.1.le,hlt⟩,hc⟩
      exact hx.1.ne (mem_singleton_iff.mp (htE ▸ hxE)).symm
    · have hx' : x-1 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (le_of_not_gt hlt),by linarith [hx.2,ht.1.2]⟩
      have hz : πK (q ((x-1)+1)) = πK (q (x-1)) := by
        rw [hDeck]
        exact OrbitSurface.projection_smul K ⟨γ,Subgroup.mem_zpowers γ⟩ (q (x-1))
      rw [sub_add_cancel] at hz
      have hxEvent : πK (q (x-1)) ∈ range rail := hz ▸ hc
      have hxE : x-1 ∈ E := ⟨hx',hxEvent⟩
      have he : x-1 = t := mem_singleton_iff.mp (htE ▸ hxE)
      exact hx.2.not_ge (by linarith)
  have hAvoid (x : ℝ) (hx : x ∈ Ioo t (t+1)) : θ x ≠ s+(n:ℝ)*L ∧ θ x ≠ s+(n:ℝ)*L+L := by
    exact ⟨fun he => hNone x hx ((hMem x).mpr ⟨n,he⟩),
      fun he => hNone x hx ((hMem x).mpr ⟨n+1,by push_cast; linarith⟩)⟩
  exact ⟨t,ht.1,n,htE,hn,hn',original_arc_in_strip_of_unique_angular_crossing θ hθ
    (translationLength_pos γ hγ) hn hn' hAvoid⟩

/-- Iterate actual two-contact deletions on a literal period until its
unavoidable cyclic contact is unique. -/
theorem exists_actual_cyclic_motion_with_one_crossing
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (γ : Γ) (E : (ℝ → ℍ) → Set ℝ)
    (hNonempty : ∀ p : ℝ → ℍ, ContDiff ℝ ∞ (fun t => (p t : ℂ)) →
      (∀ t, p (t + 1) = γ • p t) → (E p).Nonempty)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hDeck : ∀ t, q (t+1) = γ • q t) (fixed : Set ℍ) (Good : (ℝ → ℍ) → Prop) (hGood : Good q) :
    (E q).Finite →
    (∀ p : ℝ → ℍ, Good p → ContDiff ℝ ∞ (fun t => (p t : ℂ)) → (∀ t, p (t+1) = γ • p t) →
      (E p).Finite → 1 < (E p).ncard →
      ∃ A : CompactCutIsotopy Γ C,
        let w (t : ℝ) := A.coverLift (1,p t)
        Good w ∧ (E w).Finite ∧ (E w).ncard + 2 = (E p).ncard ∧
        ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z) = z) →
    ∃ (A : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
      (∀ t, p t = A.coverLift (1,q t)) ∧ Good p ∧ ContDiff ℝ ∞ (fun t => (p t : ℂ)) ∧
      (∀ t, p (t+1) = γ • p t) ∧ (E p).ncard = 1 ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z) = z := by
  intro hFin hStep
  have hIter (n : ℕ) : ∀ p : ℝ → ℍ, (E p).ncard = n → Good p →
      ContDiff ℝ ∞ (fun t => (p t : ℂ)) → (∀ t, p (t+1) = γ • p t) → (E p).Finite →
      ∃ (A : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
        (∀ t, w t = A.coverLift (1,p t)) ∧ Good w ∧ ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧
        (∀ t, w (t+1) = γ • w t) ∧ (E w).ncard = 1 ∧
        ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z) = z := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hn hp hSmooth hPDeck hPFin
      have hPne : (E p).Nonempty := hNonempty p hSmooth hPDeck
      have hnpos : 0 < n := hn ▸ (ncard_pos hPFin).mpr hPne
      by_cases h : 1 < n
      · obtain ⟨B,hGood',hFin',hDrop,hKeepB⟩ := hStep p hp hSmooth hPDeck hPFin (hn.symm ▸ h)
        let p₁ (t : ℝ) := B.coverLift (1,p t)
        have hP₁Deck (t : ℝ) : p₁ (t+1) = γ • p₁ t := by
          change B.coverLift (1,p (t+1)) = _
          rw [hPDeck,B.coverLift_smul]
        have hPSmooth : ContDiff ℝ ∞ (fun t => (p₁ t : ℂ)) := B.smooth_endpoint_coverLift p hSmooth
        have hLt : (E p₁).ncard < n := by
          change (E p₁).ncard + 2 = (E p).ncard at hDrop
          omega
        obtain ⟨A,w,hA,hW,hSmoothW,hDeckW,hCount,hKeepA⟩ :=
          ih _ hLt p₁ rfl hGood' hPSmooth hP₁Deck hFin'
        refine ⟨B.followedBy A,w,?_,hW,hSmoothW,hDeckW,hCount,?_⟩
        · intro t
          exact (hA t).trans (B.coverLift_followedBy A 1 (p t)).symm
        · intro t z hz
          rw [B.coverLift_followedBy,hKeepB t z hz,hKeepA t z hz]
      · have hOne : n = 1 := by omega
        let A : CompactCutIsotopy Γ C := CompactCutIsotopy.identity
        have hFix (t : unitInterval) (z : ℍ) : A.coverLift (t,z) = z :=
          A.coverLift_eq_self_of_projected_fixed z (fun _ => rfl) t
        exact ⟨A,p,fun t => (hFix 1 (p t)).symm,hp,hSmooth,hPDeck,hn.trans hOne,fun t z _ => hFix t z⟩
  exact hIter (E q).ncard q rfl hGood hq hDeck hFin

/-- Repeat available actual cap deletions until one genuine crossing
remains. The same original lift, deck and protected traces travel through
composition on the original finite cut. -/
theorem exists_actual_fermi_cyclic_motion_with_one_crossing
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (s : ℝ)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hDeck : ∀ t, q (t+1) = γ • q t) (fixed : Set ℍ) (Good : (ℝ → ℍ) → Prop) (hGood : Good q) :
    let P := conjugator γ hγ
    let πK := OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ)))
    let rail (r : ℝ) := πK (P • fermiPoint r s)
    let E (p : ℝ → ℍ) := Ico (0 : ℝ) 1 ∩ (πK ∘ p) ⁻¹' range rail
    (E q).Finite →
    (∀ p : ℝ → ℍ, Good p → ContDiff ℝ ∞ (fun t => (p t : ℂ)) → (∀ t, p (t+1) = γ • p t) →
      (E p).Finite → 1 < (E p).ncard →
      ∃ A : CompactCutIsotopy Γ C,
        let w (t : ℝ) := A.coverLift (1,p t)
        Good w ∧ (E w).Finite ∧ (E w).ncard + 2 = (E p).ncard ∧
        ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z) = z) →
    ∃ (A : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
      (∀ t, p t = A.coverLift (1,q t)) ∧ Good p ∧ ContDiff ℝ ∞ (fun t => (p t : ℂ)) ∧
      (∀ t, p (t+1) = γ • p t) ∧ (E p).ncard = 1 ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z) = z := by
  let P := conjugator γ hγ
  let πK := OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ)))
  let rail (r : ℝ) := πK (P • fermiPoint r s)
  let E (p : ℝ → ℍ) := Ico (0 : ℝ) 1 ∩ (πK ∘ p) ⁻¹' range rail
  exact exists_actual_cyclic_motion_with_one_crossing γ E
    (fun p h pDeck =>
      actual_fermi_cyclic_period_contact_nonempty (γ : SL(2, ℝ)) hγ s p h pDeck)
    q hq hDeck fixed Good hGood


end WP.Spectral.RelativeGeodesic
