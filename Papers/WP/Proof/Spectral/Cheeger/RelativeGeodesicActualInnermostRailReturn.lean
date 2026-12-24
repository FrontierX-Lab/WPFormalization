import Mathlib.Algebra.Order.ToIntervalMod
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualRailChambers
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiReturnCap

/-! The original periodic crossing sequence yields an innermost protected return on the actual cut. -/


/-! Finite descent to an innermost genuine Fermi return in the original
finite cut, preserving the literal lifted contour and rail. -/

noncomputable section
set_option autoImplicit false

open Filter Function Metric Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- An actual chronological segment of one original deck-translated
lift returning to a physical rail between two specified ordered feet. -/
structure OriginalFermiRailReturn (Γ : Subgroup SL(2, ℝ)) (q p : ℝ → ℍ) (a b : ℝ) where
  deck : Γ
  start : ℝ
  finish : ℝ
  ordered : start < finish
  short : finish < start + 1
  feet : (deck • q start = p a ∧ deck • q finish = p b) ∨
    (deck • q start = p b ∧ deck • q finish = p a)
  noInterveningHit : ∀ t ∈ Ioo start finish,
    OrbitSurface.projection Γ (deck • q t) ∉ range (OrbitSurface.projection Γ ∘ p)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Starting with one original physical return and finitely many
original transverse projected crossings, an actual innermost return
bounds a charted compact cap. Its interior misses the original contour,
and the larger open sheet avoids every already positioned non-null
contour disjoint from the moving curve and the rail. -/
theorem exists_actual_fermi_innermost_return_chart {ι : Type*} [Finite ι]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : Continuous q)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t)
    (hg : 2 < |Matrix.trace (g : SL(2, ℝ)).val|) (hgOne : g ≠ 1)
    (f₀ : ClosedLoop (OrbitSurface Γ)) (hf₀ : f₀.Simple)
    (lift : C(unitInterval, ℍ)) (hlift : ∀ t, π (lift t) = f₀.map t)
    (γ : Γ) (hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    {r a₀ b₀ : ℝ} (hAB : a₀ < b₀)
    (hr : |r| < Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (hBaseWidth : |b₀ - a₀| < translationLength (γ : SL(2, ℝ)))
    (hOldInterior : f.trace ⊆ interior (imageDomain Γ C))
    (placed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (placed i) ≠ 1)
    (hAvoidOld : ∀ i, Disjoint (placed i).trace f.trace) :
    let frame := conjugator γ hγ
    let p := fun s : ℝ => frame • fermiPoint r s
    let radius := fun (δ : Γ) (t : ℝ) => (fermiFrameChart frame (δ • q t)).1
    (∀ δ, ContDiff ℝ 1 (radius δ)) →
    (∀ δ t, radius δ t = r → deriv (radius δ) t ≠ 0) →
    (∀ s, π (p s) ∈ interior (imageDomain Γ C)) →
    (∀ i, Disjoint (placed i).trace (range (π ∘ p))) →
    (f.trace ∩ range (π ∘ p)).Finite →
    OriginalFermiRailReturn Γ q p a₀ b₀ →
    ∃ (a b : ℝ) (R : OriginalFermiRailReturn Γ q p a b) (e : ℂ ≃ₜ ℍ) (Ω : Set ℍ),
      a₀ ≤ a ∧ a < b ∧ b ≤ b₀ ∧
      frontier (e '' closedBall (0 : ℂ) 1) =
        (fun t : ℝ => R.deck • q t) '' Icc R.start R.finish ∪ p '' Icc a b ∧
      e '' closedBall (0 : ℂ) 1 ⊆ Ω ∧ IsOpen Ω ∧ InjOn π Ω ∧
      Ω ⊆ cutComponent Δ F z ∧ π '' Ω ⊆ interior (imageDomain Γ C) ∧
      Disjoint (π '' interior (e '' closedBall (0 : ℂ) 1)) f.trace ∧
      Disjoint (Ioo a b) ((π ∘ p) ⁻¹' f.trace) ∧
      ∀ i, Disjoint (placed i).trace (π '' Ω) := by
  classical
  let frame := conjugator γ hγ
  let p (s : ℝ) := frame • fermiPoint r s
  let radius (δ : Γ) (t : ℝ) := (fermiFrameChart frame (δ • q t)).1
  change (∀ δ, ContDiff ℝ 1 (radius δ)) →
    (∀ δ t, radius δ t = r → deriv (radius δ) t ≠ 0) →
    (∀ s, π (p s) ∈ interior (imageDomain Γ C)) →
    (∀ i, Disjoint (placed i).trace (range (π ∘ p))) →
    (f.trace ∩ range (π ∘ p)).Finite →
    OriginalFermiRailReturn Γ q p a₀ b₀ → _
  intro hSmooth hTransverse hRailInterior hAvoidRail hProjectedFinite first
  let w (δ : Γ) (t : ℝ) := δ • q t
  let mono (δ : Γ) := δ * g * δ⁻¹
  have hw (δ : Γ) : Continuous (w δ) := (continuous_const_smul (δ : SL(2, ℝ))).comp hq
  have hwProj (δ : Γ) (t : unitInterval) : π (w δ t.val) = f.map t :=
    (OrbitSurface.projection_smul Γ δ (q t.val)).trans (hProj t)
  have hwDeck (δ : Γ) (t : ℝ) : w δ (t + 1) = mono δ • w δ t := by
    change δ • q (t + 1) = (δ * g * δ⁻¹) • (δ • q t)
    rw [hDeck]
    simp only [mul_smul, inv_smul_smul]
  have hMono (δ : Γ) : 2 < |Matrix.trace (mono δ : SL(2, ℝ)).val| := by
    change 2 < |Matrix.trace (((δ : SL(2, ℝ)) * (g : SL(2, ℝ))) * (δ : SL(2, ℝ))⁻¹).val|
    rwa [trace_conjugate]
  have hMonoOne (δ : Γ) : mono δ ≠ 1 := by
    intro he
    apply hgOne
    have h := congrArg (fun x : Γ => δ⁻¹ * x * δ) he
    simpa [mono, mul_assoc] using h
  have hwTrace (δ : Γ) : range (π ∘ w δ) = f.trace :=
    original_lift_projected_trace_eq f (w δ) (hwProj δ) (mono δ) (hwDeck δ)
  have hwInterior (δ : Γ) (t : ℝ) : π (w δ t) ∈ interior (imageDomain Γ C) := by
    apply hOldInterior
    rw [← hwTrace δ]
    exact mem_range_self t
  have hCap (a b : ℝ) (hab : a < b) (R : OriginalFermiRailReturn Γ q p a b) :
      ∃ (e : ℂ ≃ₜ ℍ) (Ω : Set ℍ),
        frontier (e '' closedBall (0 : ℂ) 1) =
          w R.deck '' Icc R.start R.finish ∪ p '' Icc a b ∧
        e '' closedBall (0 : ℂ) 1 ⊆ Ω ∧ IsOpen Ω ∧ InjOn π Ω ∧
        Ω ⊆ cutComponent Δ F z ∧ π '' Ω ⊆ interior (imageDomain Γ C) ∧
        ∀ i, Disjoint (placed i).trace (π '' Ω) := by
    have hwAvoid (i : ι) : Disjoint (placed i).trace (π '' range (w R.deck)) := by
      rw [← range_comp, hwTrace]
      exact hAvoidOld i
    let S := w R.deck
    rcases R.feet with h | h
    · simpa only [uIcc_of_le hab.le] using exists_actual_cut_fermi_return_bigon_chart Δ F z hz
        f hf S
        (hw R.deck) (hwProj R.deck) (mono R.deck) (hwDeck R.deck)
        f₀ hf₀ lift hlift γ hEnd hγ R.ordered R.short le_rfl hr h.1 h.2
        (fun t _ => hwInterior R.deck t) hRailInterior R.noInterveningHit placed hNonNull hwAvoid hAvoidRail
    · simpa only [uIcc_comm b a, uIcc_of_le hab.le] using exists_actual_cut_fermi_return_bigon_chart Δ F z hz
        f hf S
        (hw R.deck) (hwProj R.deck) (mono R.deck) (hwDeck R.deck)
        f₀ hf₀ lift hlift γ hEnd hγ R.ordered R.short le_rfl hr h.1 h.2
        (fun t _ => hwInterior R.deck t) hRailInterior R.noInterveningHit placed hNonNull hwAvoid hAvoidRail
  have hGeometry {a b : ℝ} (R : OriginalFermiRailReturn Γ q p a b) (e : ℂ ≃ₜ ℍ)
      (hInj : InjOn π (e '' closedBall (0 : ℂ) 1))
      (hFront : frontier (e '' closedBall (0 : ℂ) 1) =
        w R.deck '' Icc R.start R.finish ∪ p '' Icc a b) :
      (∀ t ∈ Icc R.start R.finish, ∀ᶠ s in 𝓝 t,
        w R.deck s ∉ interior (e '' closedBall (0 : ℂ) 1)) ∧
      ∀ c ∈ Ioo a b, π (p c) ∈ f.trace →
        ∃ (θ : Γ) (u v s₁ s₂ : ℝ), u < v ∧ v < u + 1 ∧
          s₁ ∈ Ioo a b ∧ s₂ ∈ Ioo a b ∧ s₁ ≠ s₂ ∧ (s₁ = c ∨ s₂ = c) ∧
          θ • w R.deck u = p s₁ ∧ θ • w R.deck v = p s₂ ∧
          ∀ t ∈ Ioo u v, π (θ • w R.deck t) ∉ range (π ∘ p) := by
    apply actual_fermi_return_cap_old_arm_and_nested_returns f hf (w R.deck) (hw R.deck)
      (hwProj R.deck) (mono R.deck) (hwDeck R.deck) (hMono R.deck) (hMonoOne R.deck)
      f₀ hf₀ lift hlift γ hEnd hγ R.ordered hr e hInj
    · intro δ
      simpa only [radius, w, mul_smul] using hSmooth (δ * R.deck)
    · intro δ t hT
      have hT' : radius (δ * R.deck) t = r := by simpa only [radius, w, mul_smul] using hT
      simpa only [radius, w, mul_smul] using hTransverse (δ * R.deck) t hT'
    · exact hFront
    · exact R.feet
    · exact R.noInterveningHit
  let E := Icc a₀ b₀ ∩ (π ∘ p) ⁻¹' f.trace
  have hpInj : Function.Injective p := by
    intro x y he
    have h := congrArg (fermiFrameChart frame) he
    rw [fermiFrameChart_apply_fermiPoint, fermiFrameChart_apply_fermiPoint] at h
    exact congrArg Prod.snd h
  have hRailInj : InjOn π (p '' Icc a₀ b₀) := by
    simpa only [uIcc_of_le hAB.le] using
      actual_fermiRail_projected_injOn_short_span f₀ hf₀ lift hlift γ hEnd hγ le_rfl hr hBaseWidth
  have hEMap : MapsTo (π ∘ p) E (f.trace ∩ range (π ∘ p)) :=
    fun s hs => ⟨hs.2, mem_range_self s⟩
  have hEInj : InjOn (π ∘ p) E :=
    fun _ hs _ ht he => hpInj (hRailInj (mem_image_of_mem p hs.1) (mem_image_of_mem p ht.1) he)
  have hE : E.Finite := hProjectedFinite.of_injOn hEMap hEInj
  let candidate (a b : ℝ) := a₀ ≤ a ∧ b ≤ b₀ ∧ Nonempty (OriginalFermiRailReturn Γ q p a b)
  have hNested {a b c : ℝ} (hab : a < b) (hc : candidate a b)
      (hcE : c ∈ hE.toFinset) (hcI : c ∈ Ioo a b) :
      ∃ x y : ℝ, a < x ∧ x < y ∧ y < b ∧ candidate x y ∧ (c = x ∨ c = y) := by
    obtain ⟨hLow, hHigh, ⟨R⟩⟩ := hc
    obtain ⟨e, Ω, hFront, hKΩ, _, hInjΩ, _, _, _⟩ := hCap a b hab R
    have hcTrace : π (p c) ∈ f.trace := (hE.mem_toFinset.mp hcE).2
    obtain ⟨θ, u, v, s₁, s₂, huv, hShort, h₁, h₂, hNe, hHere, hs₁, hs₂, hBetween⟩ :=
      (hGeometry R e (hInjΩ.mono hKΩ) hFront).2 c hcI hcTrace
    have hStart : (θ * R.deck) • q u = p s₁ := by rw [mul_smul]; exact hs₁
    have hFinish : (θ * R.deck) • q v = p s₂ := by rw [mul_smul]; exact hs₂
    have hAvoid (s : ℝ) (hs : s ∈ Ioo u v) : π ((θ * R.deck) • q s) ∉ range (π ∘ p) := by
      rw [mul_smul]
      exact hBetween s hs
    rcases lt_or_gt_of_ne hNe with h | h
    · exact ⟨s₁, s₂, h₁.1, h, h₂.2,
        ⟨hLow.trans h₁.1.le, h₂.2.le.trans hHigh,
          ⟨θ * R.deck, u, v, huv, hShort, Or.inl ⟨hStart, hFinish⟩, hAvoid⟩⟩,
        hHere.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)⟩
    · exact ⟨s₂, s₁, h₂.1, h, h₁.2,
        ⟨hLow.trans h₂.1.le, h₁.2.le.trans hHigh,
          ⟨θ * R.deck, u, v, huv, hShort, Or.inr ⟨hStart, hFinish⟩, hAvoid⟩⟩,
        hHere.elim (fun he => Or.inr he.symm) (fun he => Or.inl he.symm)⟩
  obtain ⟨a, b, hab, ⟨ha, hb, ⟨R⟩⟩, hNo⟩ := exists_return_without_extra_rail_foot hE.toFinset candidate
    ⟨a₀, b₀, hAB, le_rfl, le_rfl, ⟨first⟩⟩ hNested
  obtain ⟨e, Ω, hFront, hKΩ, hΩ, hInjΩ, hΩCut, hΩInside, hAvoid⟩ := hCap a b hab R
  have hNoFoot : Disjoint (Ioo a b) ((π ∘ p) ⁻¹' f.trace) := by
    apply disjoint_left.mpr
    intro s hs he
    apply disjoint_left.mp hNo hs
    exact hE.mem_toFinset.mpr ⟨⟨ha.trans hs.1.le, hs.2.le.trans hb⟩, he⟩
  let A := w R.deck '' Icc R.start R.finish
  let B := p '' Icc a b
  have haA : w R.deck R.start ∈ A := ⟨R.start, ⟨le_rfl, R.ordered.le⟩, rfl⟩
  have hbA : w R.deck R.finish ∈ A := ⟨R.finish, ⟨R.ordered.le, le_rfl⟩, rfl⟩
  have hEndsA : p a ∈ A ∧ p b ∈ A := by
    rcases R.feet with h | h
    · exact ⟨h.1 ▸ haA, h.2 ▸ hbA⟩
    · exact ⟨h.2 ▸ hbA, h.1 ▸ haA⟩
  have hNoExtra : ∀ y ∈ B \ A, π y ∉ f.trace := by
    intro y hy he
    obtain ⟨s, hs, rfl⟩ := hy.1
    have hSa : a ≠ s := fun h => hy.2 (h ▸ hEndsA.1)
    have hSb : s ≠ b := fun h => hy.2 (h.symm ▸ hEndsA.2)
    exact disjoint_left.mp hNoFoot ⟨lt_of_le_of_ne hs.1 hSa, lt_of_le_of_ne hs.2 hSb⟩ he
  have hClear := original_return_cap_interior_clean_of_no_extra_rail_foot
    f hf (w R.deck) (hw R.deck) (hwProj R.deck) (mono R.deck) (hwDeck R.deck) (hMono R.deck)
    ((isCompact_closedBall _ _).image e.continuous) hFront
    (hGeometry R e (hInjΩ.mono hKΩ) hFront).1 hNoExtra
  exact ⟨a, b, R, e, Ω, ha, hab, hb, hFront, hKΩ, hΩ, hInjΩ, hΩCut, hΩInside, hClear, hNoFoot, hAvoid⟩


end WP.Spectral.RelativeGeodesic

end


/-! From the original projected chronological crossings to a short
return in the original physical rail of a literal cut-group subgroup. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable {D : Subgroup SL(2, ℝ)} [DiscreteTopology D] [IsCancelSMul D ℍ]

local notation "π" => OrbitSurface.projection D

/-- The original chronological crossings yield a genuine return to a
single rail segment of length less than its actual deck period. The
matrix subgroup may be the original finite cut's component stabilizer. -/
theorem exists_short_original_fermi_rail_return_of_ordered_crossings {ι : Type*}
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (hD : D ≤ l.group)
    (f : ClosedLoop (OrbitSurface D)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : Continuous q)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (γ : D) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (H : ℍ ≃ₜ ℍ) (hEquiv : ∀ (δ : D) x, H (δ • x) = δ • H x)
    {a b r : ℝ} (hZero : 0 ∈ Ioo a b) (hr : r ∈ Ioo a b)
    (event : ℤ → ℝ) (hStrict : StrictMono event) {n : ℕ} (hn : 0 < n)
    (hPeriod : ∀ i, event (i + (n : ℤ)) = event i + 1)
    (placed : ι → ClosedLoop (OrbitSurface D))
    (hAvoidOld : ∀ i, Disjoint (placed i).trace (π '' range q)) :
    let frame := conjugator γ hγ
    let p : ℝ → ℍ := fun s => frame • fermiPoint r s
    let radius (δ : D) (t : ℝ) := (fermiFrameChart frame (δ • q t)).1
    (∀ R s : ℝ, R ∈ Icc a b → R + r ∈ Icc a b →
      H (frame • fermiPoint R s) = frame • fermiPoint (R + r) s) →
    (∀ δ, ContDiff ℝ 1 (radius δ)) →
    (∀ δ t, radius δ t = r → deriv (radius δ) t ≠ 0) →
    (∀ t, π (q t) ∈ (π ∘ p) '' Icc 0 (translationLength (γ : SL(2, ℝ))) ↔ t ∈ range event) →
    (∀ i, Disjoint (placed i).trace (range (π ∘ p))) →
    ∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ |s₂ - s₁| < translationLength (γ : SL(2, ℝ)) ∧
      Nonempty (OriginalFermiRailReturn D q p s₁ s₂) := by
  let frame := conjugator γ hγ
  let p (s : ℝ) : ℍ := frame • fermiPoint r s
  let radius (δ : D) (t : ℝ) := (fermiFrameChart frame (δ • q t)).1
  change (∀ R s : ℝ, R ∈ Icc a b → R + r ∈ Icc a b →
      H (frame • fermiPoint R s) = frame • fermiPoint (R + r) s) →
    (∀ δ, ContDiff ℝ 1 (radius δ)) →
    (∀ δ t, radius δ t = r → deriv (radius δ) t ≠ 0) →
    (∀ t, π (q t) ∈ (π ∘ p) '' Icc 0 (translationLength (γ : SL(2, ℝ))) ↔ t ∈ range event) →
    (∀ i, Disjoint (placed i).trace (range (π ∘ p))) → _
  intro hTranslate hSmooth hDeriv hEvents hAvoidRail
  have hRaw : ∃ (i : ℤ) (δ : D) (s₁ s₂ : ℝ),
      event i < event (i + 1) ∧ event (i + 1) < event i + 1 ∧
      δ • q (event i) = p s₁ ∧ δ • q (event (i + 1)) = p s₂ ∧
      ∀ t ∈ Ioo (event i) (event (i + 1)), π (δ • q t) ∉ range (π ∘ p) := by
    obtain ⟨P, L, hGroup, _⟩ := exists_surface_group_with_original_coherent_subgroup Γ l D hD
    subst D
    let q₀ : C(unitInterval, ℍ) := ⟨fun t => q t.val, hq.comp continuous_subtype_val⟩
    have hEnd : q₀ 1 = (γ : SL(2, ℝ)) • q₀ 0 := by
      change q 1 = γ • q 0
      simpa only [zero_add] using hDeck 0
    exact exists_original_return_of_ordered_fermi_crossings P L f hf q₀ hProj γ hEnd hγ
      q hq hDeck H hEquiv hZero hr event hStrict hn hPeriod placed hAvoidOld
      hTranslate hSmooth hDeriv hEvents hAvoidRail
  obtain ⟨i, δ, s₁, s₂, hOrder, hShort, hFirst, hLast, hNoHit⟩ := hRaw
  let q' (t : ℝ) := δ • q t
  have hq' : Continuous q' := (continuous_const_smul δ).comp hq
  have hProj' (t : unitInterval) : π (q' t.val) = f.map t := by
    change π (δ • q t.val) = f.map t
    rw [OrbitSurface.projection_smul, hProj]
  have hDeck' (t : ℝ) : q' (t + 1) = (δ * γ * δ⁻¹) • q' t := by
    change δ • q (t + 1) = (δ * γ * δ⁻¹) • (δ • q t)
    rw [hDeck, ← mul_smul, ← mul_smul, inv_mul_cancel_right]
  have hNoLevel (t : ℝ) (ht : t ∈ Ioo (event i) (event (i + 1))) :
      (fermiFrameChart frame (q' t)).1 ≠ r := by
    intro he
    have hp := fermiFrameChart_point_apply frame (q' t)
    rw [he] at hp
    exact hNoHit t ht ⟨(fermiFrameChart frame (q' t)).2, congrArg π hp⟩
  have hSpan := (actual_original_return_fermi_rail_span f hf q' hq' hProj' _ hDeck'
    γ hγ hOrder hShort hFirst hLast hNoLevel).1
  have hNe : s₁ ≠ s₂ := by
    intro he
    have hInj := (original_short_arc_projection_and_deck_disjointness f hf q' hProj' _
      hDeck' hShort).1
    apply hOrder.ne
    apply hInj (left_mem_Icc.mpr hOrder.le) (right_mem_Icc.mpr hOrder.le)
    exact congrArg π (hFirst.trans (he.symm ▸ hLast.symm))
  obtain h | h := lt_or_gt_of_ne hNe
  · exact ⟨s₁, s₂, h, hSpan, ⟨⟨δ, event i, event (i + 1), hOrder, hShort,
      Or.inl ⟨hFirst, hLast⟩, hNoHit⟩⟩⟩
  · exact ⟨s₂, s₁, h, by rwa [abs_sub_comm], ⟨⟨δ, event i, event (i + 1), hOrder,
      hShort, Or.inr ⟨hFirst, hLast⟩, hNoHit⟩⟩⟩


end WP.Spectral.RelativeGeodesic

end


/-! Run the first-wall-return and innermost-cap proofs in the actual same
finite-cut component, starting from the original lifted crossing data. -/

noncomputable section
set_option autoImplicit false

open Function Metric Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Every nonempty chronologically ordered set of transverse crossings
in the actual relative piece supplies a clean innermost cap. It retains
the original lifted parameters, is covered injectively, and has an
open support sheet avoiding the already placed non-null contours. -/
theorem exists_actual_innermost_fermi_return_of_ordered_crossings {ι : Type*} [Finite ι]
    (P : SurfaceGroup) (l : SL2Lift (Deck P)) (hΔ : Δ ≤ l.group)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : Continuous q)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (γ : Γ) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (H : ℍ ≃ₜ ℍ) (hEquiv : ∀ (δ : Γ) x, H (δ • x) = δ • H x)
    {a b r : ℝ} (hZero : 0 ∈ Ioo a b) (hr : r ∈ Ioo a b)
    (hrTube : |r| < Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (event : ℤ → ℝ) (hStrict : StrictMono event) {n : ℕ} (hn : 0 < n)
    (hPeriod : ∀ i, event (i + (n : ℤ)) = event i + 1)
    (hOldInterior : f.trace ⊆ interior (imageDomain Γ C))
    (placed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (placed i) ≠ 1)
    (hAvoidOld : ∀ i, Disjoint (placed i).trace f.trace) :
    let frame := conjugator γ hγ
    let p : ℝ → ℍ := fun s => frame • fermiPoint r s
    let radius : Γ → ℝ → ℝ := fun δ t => (fermiFrameChart frame (δ • q t)).1
    (∀ R s : ℝ, R ∈ Icc a b → R + r ∈ Icc a b →
      H (frame • fermiPoint R s) = frame • fermiPoint (R + r) s) →
    (∀ δ, ContDiff ℝ 1 (radius δ)) →
    (∀ δ t, radius δ t = r → deriv (radius δ) t ≠ 0) →
    (∀ t, π (q t) ∈ (π ∘ p) '' Icc 0 (translationLength (γ : SL(2, ℝ))) ↔ t ∈ range event) →
    (∀ s, π (p s) ∈ interior (imageDomain Γ C)) →
    (∀ i, Disjoint (placed i).trace (range (π ∘ p))) →
    (f.trace ∩ range (π ∘ p)).Finite →
    ∃ (u v : ℝ) (R : OriginalFermiRailReturn Γ q p u v) (e : ℂ ≃ₜ ℍ) (Ω : Set ℍ),
      u < v ∧ frontier (e '' closedBall (0 : ℂ) 1) =
        (fun t : ℝ => R.deck • q t) '' Icc R.start R.finish ∪ p '' Icc u v ∧
      e '' closedBall (0 : ℂ) 1 ⊆ Ω ∧ IsOpen Ω ∧ InjOn π Ω ∧
      Ω ⊆ cutComponent Δ F z ∧ π '' Ω ⊆ interior (imageDomain Γ C) ∧
      Disjoint (π '' interior (e '' closedBall (0 : ℂ) 1)) f.trace ∧
      Disjoint (Ioo u v) ((π ∘ p) ⁻¹' f.trace) ∧
      ∀ i, Disjoint (placed i).trace (π '' Ω) := by
  let frame := conjugator γ hγ
  let p (s : ℝ) : ℍ := frame • fermiPoint r s
  let radius (δ : Γ) (t : ℝ) := (fermiFrameChart frame (δ • q t)).1
  change (∀ R s : ℝ, R ∈ Icc a b → R + r ∈ Icc a b →
      H (frame • fermiPoint R s) = frame • fermiPoint (R + r) s) →
    (∀ δ, ContDiff ℝ 1 (radius δ)) →
    (∀ δ t, radius δ t = r → deriv (radius δ) t ≠ 0) →
    (∀ t, π (q t) ∈ (π ∘ p) '' Icc 0 (translationLength (γ : SL(2, ℝ))) ↔ t ∈ range event) →
    (∀ s, π (p s) ∈ interior (imageDomain Γ C)) →
    (∀ i, Disjoint (placed i).trace (range (π ∘ p))) →
    (f.trace ∩ range (π ∘ p)).Finite → _
  intro hTranslate hSmooth hDeriv hEvents hRailInterior hAvoidRail hFinite
  have hPer : Periodic (π ∘ q) 1 := by
    intro t
    change π (q (t + 1)) = π (q t)
    rw [hDeck, OrbitSurface.projection_smul]
  have hTrace : π '' range q ⊆ f.trace := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    let hp : (0 : ℝ) < 1 := zero_lt_one
    let u := toIcoMod hp 0 t
    have hu : u ∈ Ico (0 : ℝ) 1 := toIcoMod_mem_Ico' hp t
    let s : unitInterval := ⟨u, hu.1, hu.2.le⟩
    have he := (hPer.zsmul (toIcoDiv hp 0 t)) u
    change (π ∘ q) (toIcoMod hp 0 t + toIcoDiv hp 0 t • 1) = (π ∘ q) u at he
    rw [toIcoMod_add_toIcoDiv_zsmul] at he
    exact ⟨s, (hProj s).symm.trans he.symm⟩
  have hAvoidFull (i : ι) : Disjoint (placed i).trace (π '' range q) :=
    (hAvoidOld i).mono_right hTrace
  obtain ⟨s₁, s₂, hOrdered, hSpan, ⟨R⟩⟩ :=
    exists_short_original_fermi_rail_return_of_ordered_crossings P l
      ((pieceGroup_le Δ F z).trans hΔ) f hf q hq hProj γ hDeck hγ H hEquiv
      hZero hr event hStrict hn hPeriod placed hAvoidFull
      hTranslate hSmooth hDeriv hEvents hAvoidRail
  let q₀ : C(unitInterval, ℍ) := ⟨fun t => q t.val, hq.comp continuous_subtype_val⟩
  have hEnd : q₀ 1 = (γ : SL(2, ℝ)) • q₀ 0 := by
    change q 1 = γ • q 0
    simpa only [zero_add] using hDeck 0
  have hγOne : γ ≠ 1 := by
    intro he
    have hTraceOne : Matrix.trace (γ : SL(2, ℝ)).val = 2 := by
      rw [he]
      norm_num [Matrix.trace, Matrix.one_apply]
    rw [hTraceOne, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hγ
    exact lt_irrefl _ hγ
  obtain ⟨u, v, R', e, Ω, _, hUV, _, hRest⟩ :=
    exists_actual_fermi_innermost_return_chart Δ F z hz f hf q hq hProj γ hDeck hγ hγOne
      f hf q₀ hProj γ hEnd hγ hOrdered hrTube hSpan hOldInterior placed hNonNull
      hAvoidOld hSmooth hDeriv hRailInterior hAvoidRail hFinite R
  exact ⟨u, v, R', e, Ω, hUV, hRest⟩


end WP.Spectral.RelativeGeodesic

end
