import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspOriginalReturn
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFiniteCyclicMeridianDescent

/-! After finite actual cusp crossing deletion, read the original lift
between its two consecutive parabolic meridians. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

/-- A positively oriented original lift must hit the actual cyclic
meridian during its written unit period. -/
theorem actual_cusp_cyclic_period_contact_nonempty
    (γ P : SL(2, ℝ)) (L : ℝ) (hL : 0 < L)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L)
    (flip : Bool) (s : ℝ)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hDeck : ∀ t, q (t+1) = γ • q t) :
    let πK := OrbitSurface.projection (Subgroup.zpowers γ)
    let rail (r : ℝ) := πK (originalCuspChartPoint P flip r s)
    (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range rail).Nonempty := by
  let πK := OrbitSurface.projection (Subgroup.zpowers γ)
  let θ (t : ℝ) := (originalCuspSecantChart P flip (q t)).re
  let rail (r : ℝ) := πK (originalCuspChartPoint P flip r s)
  change (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range rail).Nonempty
  have hMem (t : ℝ) : πK (q t) ∈ range rail ↔ ∃ n : ℤ, θ t = s+(n : ℝ)*L :=
    actual_cusp_chart_meridian_mem_iff γ P L hForm flip s (q t)
  by_cases hStart : πK (q 0) ∈ range rail
  · exact ⟨0,⟨le_rfl,zero_lt_one⟩,hStart⟩
  have hθ : Continuous θ := Complex.continuous_re.comp
    ((originalCuspSecantChart_contDiff_curve P flip q hq).continuous)
  have hStep : θ (0+1) = θ 0+L := by
    change (originalCuspSecantChart P flip (q (0 + 1))).re = _
    rw [hDeck, originalCuspSecantChart_deck_add P γ flip L hForm,
      Complex.add_re, Complex.ofReal_re]
  obtain ⟨t,ht,n,hn⟩ := exists_crossing_of_positive_original_angular_period
    θ hθ hL hStep (fun n he => hStart ((hMem 0).mpr ⟨n,he⟩))
  exact ⟨t,⟨ht.1.le,by simpa only [zero_add] using ht.2⟩,(hMem t).mpr ⟨n,hn⟩⟩

/-- The unique actual contact leaves the original open lift in the
physical strip between its two consecutive genuine deck translates. -/
theorem actual_cusp_original_open_strip_of_one_cyclic_contact
    (γ P : SL(2, ℝ)) (L : ℝ) (hL : 0 < L)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L)
    (flip : Bool) (s : ℝ)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hDeck : ∀ t, q (t+1) = γ • q t) :
    let θ (t : ℝ) := (originalCuspSecantChart P flip (q t)).re
    let πK := OrbitSurface.projection (Subgroup.zpowers γ)
    let rail (r : ℝ) := πK (originalCuspChartPoint P flip r s)
    let E := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range rail
    E.ncard = 1 → ∃ t ∈ Ico (0 : ℝ) 1, ∃ n : ℤ,
      E = {t} ∧ θ t = s+(n : ℝ)*L ∧ θ (t+1) = s+(n : ℝ)*L+L ∧
      MapsTo θ (Ioo t (t+1)) (Ioo (s+(n : ℝ)*L) (s+(n : ℝ)*L+L)) := by
  let θ (t : ℝ) := (originalCuspSecantChart P flip (q t)).re
  let K := Subgroup.zpowers γ
  let πK := OrbitSurface.projection K
  let rail (r : ℝ) := πK (originalCuspChartPoint P flip r s)
  let E := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range rail
  change E.ncard = 1 → _
  intro hOne
  obtain ⟨t,htE⟩ := ncard_eq_one.mp hOne
  have ht : t ∈ E := htE.symm ▸ mem_singleton t
  have hMem (r : ℝ) : πK (q r) ∈ range rail ↔ ∃ n : ℤ, θ r = s+(n : ℝ)*L :=
    actual_cusp_chart_meridian_mem_iff γ P L hForm flip s (q r)
  obtain ⟨n,hn⟩ := (hMem t).mp ht.2
  have hStep (x : ℝ) : θ (x+1) = θ x+L := by
    change (originalCuspSecantChart P flip (q (x + 1))).re = _
    rw [hDeck, originalCuspSecantChart_deck_add P γ flip L hForm,
      Complex.add_re, Complex.ofReal_re]
  have hn' : θ (t+1) = s+(n : ℝ)*L+L := (hStep t).trans (congrArg (· + L) hn)
  have hθ : Continuous θ := Complex.continuous_re.comp
    ((originalCuspSecantChart_contDiff_curve P flip q hq).continuous)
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
    hL hn hn' hAvoid⟩

private def homeomorph_loop {X : Type*} [TopologicalSpace X] (A : X ≃ₜ X) (f : ClosedLoop X) : ClosedLoop X where
  map := ⟨A ∘ f.map,A.continuous.comp f.map.continuous⟩
  closed := congrArg A f.closed

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Native compact cut motion reduces an original outer cusp shell to
one transverse physical seam. The written lifted period is entirely in
its literal adjacent-meridian strip, with its original deck endpoint. -/
theorem exists_actual_original_cusp_single_seam_motion {ι : Type*} [Finite ι]
    (γ : Γ) (P : SL(2, ℝ)) (L : ℝ) (hL : 0 < L)
    (hForm : inFrame P γ.val = unipotent L ∨ inFrame P γ.val = -unipotent L)
    (flip : Bool) (s R : ℝ)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t+1) = γ • q t)
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let e := original_cusp_jordan_rendering γ.val P L hL.ne' hForm flip
    let render (u : ℝ → ℍ) (t : ℝ) := (e (πK (u t))).val
    let B (u : ℝ → ℍ) := (fun x : OrbitSurface K => (e x).val) ⁻¹'
      (closedRegion (range (render u)) \ closedBall 0 (Real.exp R))
    let ray (r : ℝ) := πK (originalCuspChartPoint P flip r s)
    let S (u : ℝ → ℍ) := Ico (0 : ℝ) 1 ∩ (πK ∘ u) ⁻¹' range ray
    let θ (u : ℝ → ℍ) (t : ℝ) := (originalCuspSecantChart P flip (u t)).re
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      B q ⊆ V → (∀ i, Disjoint (fixed i).trace (p '' B q)) →
      IsJordanCurve (range (render q)) → (0 : Plane) ∈ inside (range (render q)) → (∀ t, Real.exp R < ‖render q t‖) →
      (∀ (t : ℝ) (n : ℤ), θ q t = s+(n : ℝ)*L → deriv (θ q) t ≠ 0) → (S q).Finite →
      ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ) (t₀ : ℝ) (n : ℤ),
        (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
        ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun y => (w y : ℂ)) t ≠ 0) ∧
        InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧
        (∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x) ∧
        IsJordanCurve (range (render w)) ∧ (0 : Plane) ∈ inside (range (render w)) ∧ (∀ t, Real.exp R < ‖render w t‖) ∧
        B w ⊆ V ∧ (∀ i, Disjoint (fixed i).trace (p '' B w)) ∧
        t₀ ∈ Ico (0 : ℝ) 1 ∧ S w = {t₀} ∧ θ w t₀ = s+(n : ℝ)*L ∧ θ w (t₀+1) = s+(n : ℝ)*L+L ∧
        deriv (θ w) t₀ ≠ 0 ∧ MapsTo (θ w) (Ioo t₀ (t₀+1)) (Ioo (s+(n : ℝ)*L) (s+(n : ℝ)*L+L)) := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
  let e := original_cusp_jordan_rendering γ.val P L hL.ne' hForm flip
  let render (u : ℝ → ℍ) (t : ℝ) := (e (πK (u t))).val
  let B (u : ℝ → ℍ) := (fun x : OrbitSurface K => (e x).val) ⁻¹'
    (closedRegion (range (render u)) \ closedBall 0 (Real.exp R))
  let ray (r : ℝ) := πK (originalCuspChartPoint P flip r s)
  let S (u : ℝ → ℍ) := Ico (0 : ℝ) 1 ∩ (πK ∘ u) ⁻¹' range ray
  let θ (u : ℝ → ℍ) (t : ℝ) := (originalCuspSecantChart P flip (u t)).re
  change ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) → _
  intro V hV hIV hVIn hShell hProtect hJ hOrigin hOuter hTrans hFin
  let A := π ⁻¹' (⋃ i, (fixed i).trace)
  let Good (u : ℝ → ℍ) : Prop :=
    (∃ g : ClosedLoop (OrbitSurface Γ), g.Simple ∧ ∀ t : unitInterval, π (u t.val) = g.map t) ∧
    (∀ t, deriv (fun y => (u y : ℂ)) t ≠ 0) ∧ InjOn (π ∘ u) (Ico (0 : ℝ) 1) ∧
    IsJordanCurve (range (render u)) ∧ (0 : Plane) ∈ inside (range (render u)) ∧ (∀ t, Real.exp R < ‖render u t‖) ∧
    B u ⊆ V ∧ (∀ i, Disjoint (fixed i).trace (p '' B u)) ∧
    (∀ (t : ℝ) (n : ℤ), θ u t = s+(n : ℝ)*L → deriv (θ u) t ≠ 0)
  have hGood : Good q := ⟨⟨f,hf,hProj⟩,hReg,hSimple,hJ,hOrigin,hOuter,hShell,hProtect,hTrans⟩
  have hStep (u : ℝ → ℍ) (hu : Good u) (hSmooth : ContDiff ℝ ∞ (fun t => (u t : ℂ)))
      (huDeck : ∀ t, u (t+1) = γ • u t) (huFin : (S u).Finite) (hTwo : 1 < (S u).ncard) :
      ∃ M : CompactCutIsotopy Γ C,
        let v (t : ℝ) := M.coverLift (1,u t)
        Good v ∧ (S v).Finite ∧ (S v).ncard + 2 = (S u).ncard ∧
        ∀ (t : unitInterval) z, z ∈ A → M.coverLift (t,z) = z := by
    obtain ⟨⟨g,hg,huProj⟩,huReg,huSimple,huJ,huOrigin,huOuter,huShell,huProtect,huTrans⟩ := hu
    obtain ⟨M,v,hMove,_,_,hvReg,hvSimple,hFix,_,hvFin,hvDrop,hvTrans,hvJ,hvOrigin,hvOuter,hvShell,hvProtect⟩ :=
      exists_actual_cusp_cyclic_deletion_retaining_original_outer_shell Δ F z hz
        γ P L hL.ne' hForm flip s R g hg u hSmooth huReg huProj huSimple huDeck fixed hNonNull
        V hV hIV hVIn huShell huProtect huJ huOrigin huOuter huTrans huFin hTwo
    let g' := homeomorph_loop (M.map 1) g
    have hg' : g'.Simple := fun x hx y hy he => hg hx hy ((M.map 1).injective he)
    have hvProj (t : unitInterval) : π (v t.val) = g'.map t := by
      calc
        π (v t.val) = π (M.coverLift (1,u t.val)) := congrArg π (hMove t.val)
        _ = M.map 1 (π (u t.val)) := M.coverLift_projected 1 (u t.val)
        _ = g'.map t := congrArg (M.map 1) (huProj t)
    have hGood' : Good v := ⟨⟨g',hg',hvProj⟩,hvReg,hvSimple,hvJ,hvOrigin,hvOuter,hvShell,hvProtect,hvTrans⟩
    have hId : v = fun t => M.coverLift (1,u t) := funext hMove
    refine ⟨M,?_,?_,?_,?_⟩
    · exact hId ▸ hGood'
    · exact hId ▸ hvFin
    · exact hId ▸ hvDrop
    · intro t x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hFix i t x hi
  obtain ⟨M,w,hMove,hw,hwSmooth,hwDeck,hOne,hFixed⟩ :=
    exists_actual_cyclic_motion_with_one_crossing γ S
      (fun p hp hDeck =>
        actual_cusp_cyclic_period_contact_nonempty γ.val P L hL hForm flip s p hp hDeck)
      q hq hDeck A Good hGood hFin hStep
  obtain ⟨_,hwReg,hwSimple,hwJ,hwOrigin,hwOuter,hwShell,hwProtect,hwTrans⟩ := hw
  obtain ⟨t₀,ht₀,n,hOnly,hStart,hEnd,hStrip⟩ :=
    actual_cusp_original_open_strip_of_one_cyclic_contact γ.val P L hL hForm flip s w hwSmooth hwDeck hOne
  exact ⟨M,w,t₀,n,hMove,hwDeck,hwSmooth,hwReg,hwSimple,
    fun i t x hx => hFixed t x (mem_iUnion.mpr ⟨i,hx⟩),hwJ,hwOrigin,hwOuter,hwShell,hwProtect,
    ht₀,hOnly,hStart,hEnd,hwTrans t₀ n hStart,hStrip⟩


end WP.Spectral.RelativeGeodesic
