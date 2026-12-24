import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalOuterFermiStrip
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiSingleSeamMotion

/-! Select, reduce and place the original outer Fermi seam using the
same finite cut and original periodic lift throughout. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

/-- A common regular Fermi angle has finitely many contacts with the
actual closed cyclic ray on the written period of each chosen lift. -/
theorem exists_actual_closed_fermi_ray_with_finite_transverse_contacts {ι : Type*} [Countable ι]
    (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (q : ι → ℝ → ℍ)
    (hq : ∀ i, ContDiff ℝ ∞ (fun t => (q i t : ℂ)))
    (hDeck : ∀ i t, q i (t+1) = γ • q i t) {a b : ℝ} (hab : a < b) :
    let P := conjugator γ hγ
    let πK := OrbitSurface.projection (Subgroup.zpowers γ)
    let θ (i : ι) (t : ℝ) := (originalFermiSecantChart P (q i t)).re
    let ray (s r : ℝ) := πK (P • fermiPoint r s)
    ∃ s ∈ Ioo a b, (∀ i (t : ℝ) (n : ℤ), θ i t = s+(n : ℝ)*translationLength γ → deriv (θ i) t ≠ 0) ∧
      ∀ i, (Ico (0 : ℝ) 1 ∩ (πK ∘ q i) ⁻¹' range (ray s)).Finite := by
  let P := conjugator γ hγ
  let πK := OrbitSurface.projection (Subgroup.zpowers γ)
  let d := originalFermiSecantChart P
  let θ (i : ι) (t : ℝ) := (d (q i t)).re
  let ray (s r : ℝ) := πK (P • fermiPoint r s)
  obtain ⟨s,hs,hTrans,_,hFin⟩ := exists_actual_fermi_cyclic_meridian_with_finite_contacts γ hγ q hq hDeck hab
  have hPhysical (i : ι) (t : ℝ) (n : ℤ) (hn : θ i t = s+(n : ℝ)*translationLength γ) :
      q i t ∈ ⋃ n : ℤ, range (fun r => P • fermiPoint r (s+(n : ℝ)*translationLength γ)) := by
    refine mem_iUnion.mpr ⟨n,(d (q i t)).im,?_⟩
    apply d.injective
    rw [originalFermiSecantChart_point]
    exact Complex.ext hn.symm rfl
  refine ⟨s,hs,(fun i t n hn => hTrans i t (hPhysical i t n hn)),?_⟩
  intro i
  apply (hFin i).1.subset
  rintro t ⟨ht,hr⟩
  obtain ⟨n,hn⟩ := (actual_fermi_cyclic_meridian_mem_iff γ hγ s (q i t)).mp hr
  exact ⟨Ico_subset_Icc_self ht,hPhysical i t n hn⟩

private theorem original_round_reference_disk_inside_outer_jordan {J : Set Plane} (hJ : IsJordanCurve J)
    (hOrigin : (0 : Plane) ∈ inside J) {r : ℝ} (hr : 0 < r)
    (hOuter : ∀ x ∈ J, r < ‖x‖) : closedBall (0 : Plane) r ⊆ inside J := by
  have hSep := jordan_curve_theorem hJ
  have hCover : closedBall (0 : Plane) r ⊆ inside J ∪ outside J := by
    rw [inside_union_outside]
    intro x hx hj
    exact (hOuter x hj).not_ge (by simpa only [mem_closedBall,dist_zero_right] using hx)
  apply (((convex_closedBall (0 : Plane) r).isPreconnected).subset_or_subset
    hSep.isOpen_inside hSep.isOpen_outside disjoint_inside_outside hCover).resolve_right
  intro ho
  exact disjoint_left.mp disjoint_inside_outside hOrigin (ho (mem_closedBall_self hr.le))

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Choose and remove the surplus original Fermi seam contacts, then
place both literal original endpoint germs on the exact target parallel.
Every prescribed protected trace is fixed throughout the composed cut motion. -/
theorem exists_actual_original_outer_fermi_motion_to_target_seam_germs {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (R : ℝ)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t+1) = γ • q t)
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    {a b : ℝ} (hab : a < b) :
    let P := conjugator γ hγ
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let e := original_fermi_jordan_rendering γ hγ
    let render (u : ℝ → ℍ) (t : ℝ) := (e (πK (u t))).val
    let B (u : ℝ → ℍ) := (fun x : OrbitSurface K => (e x).val) ⁻¹'
      (closedRegion (range (render u)) \ ball 0 (Real.exp R))
    let θ (u : ℝ → ℍ) (t : ℝ) := (originalFermiSecantChart P (u t)).re
    let L := translationLength (γ : SL(2, ℝ))
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      B q ⊆ V → (∀ i, Disjoint (fixed i).trace (p '' B q)) →
      IsJordanCurve (range (render q)) → (0 : Plane) ∈ inside (range (render q)) → (∀ t, Real.exp R < ‖render q t‖) →
      ∃ s ∈ Ioo a b, ∃ (A M : CompactCutIsotopy Γ C) (w : ℝ → ℍ) (t₀ : ℝ) (n : ℤ),
        (∀ t, w t = A.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
        t₀ ∈ Ico (0 : ℝ) 1 ∧ θ w t₀ = s+(n : ℝ)*L ∧ θ w (t₀+1) = s+(n : ℝ)*L+L ∧
        deriv (θ w) t₀ ≠ 0 ∧ MapsTo (θ w) (Ioo t₀ (t₀+1)) (Ioo (s+(n : ℝ)*L) (s+(n : ℝ)*L+L)) ∧
        (∀ᶠ t in 𝓝 t₀, (A.followedBy M).coverLift (1,q t) = P • fermiPoint R (θ w t)) ∧
        (∀ᶠ t in 𝓝 (t₀+1), (A.followedBy M).coverLift (1,q t) = P • fermiPoint R (θ w t)) ∧
        ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → (A.followedBy M).coverLift (t,x) = x := by
  let P := conjugator γ hγ
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
  let e := original_fermi_jordan_rendering γ hγ
  let c (y : OrbitSurface K) := (e y).val
  let render (u : ℝ → ℍ) (t : ℝ) := c (πK (u t))
  let B (u : ℝ → ℍ) := c ⁻¹' (closedRegion (range (render u)) \ ball 0 (Real.exp R))
  let B₀ (u : ℝ → ℍ) := c ⁻¹' (closedRegion (range (render u)) \ closedBall 0 (Real.exp R))
  change ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) → _
  intro V hV hIV hVIn hBV hProtect hJ hOrigin hOuter
  obtain ⟨s,hs,hTrans,hFin⟩ := exists_actual_closed_fermi_ray_with_finite_transverse_contacts
    (γ : SL(2, ℝ)) hγ (fun _ : Unit => q) (fun _ => hq) (fun _ => hDeck) hab
  have hSmall (u : ℝ → ℍ) : B₀ u ⊆ B u := preimage_mono (sdiff_subset_sdiff_right ball_subset_closedBall)
  obtain ⟨A,w,t₀,n,hMove,hWDeck,hwSmooth,_,_,hFixedA,hwJ,hwOrigin,hwOuter,hwV,hwProtect,
    ht₀,hOnly,hStart,hEnd,hDer,hStrip⟩ := exists_actual_original_outer_fermi_single_seam_motion Δ F z hz
      γ hγ s R f hf q hq hReg hProj hSimple hDeck fixed hNonNull
      V hV hIV hVIn ((hSmall q).trans hBV) (fun i => (hProtect i).mono_right (image_mono (hSmall q)))
      hJ hOrigin hOuter (hTrans ()) (hFin ())
  have hRound : closedBall (0 : Plane) (Real.exp R) ⊆ inside (range (render q)) :=
    original_round_reference_disk_inside_outer_jordan hJ hOrigin (Real.exp_pos R) (by rintro _ ⟨t,rfl⟩; exact hOuter t)
  have hMoved (y : OrbitSurface K) (hy : y ∈ B w) : y ∈ B₀ w ∨ y ∈ B q := by
    by_cases he : c y ∈ closedBall (0 : Plane) (Real.exp R)
    · exact Or.inr ⟨Or.inr (hRound he),hy.2⟩
    · exact Or.inl ⟨hy.1,he⟩
  have hBW : B w ⊆ V := fun y hy => (hMoved y hy).elim (fun h => hwV h) (fun h => hBV h)
  have hBWProtect (i : ι) : Disjoint (fixed i).trace (p '' B w) := by
    apply disjoint_left.mpr
    rintro _ hi ⟨y,hy,rfl⟩
    exact (hMoved y hy).elim (fun h => disjoint_left.mp (hwProtect i) hi (mem_image_of_mem p h))
      (fun h => disjoint_left.mp (hProtect i) hi (mem_image_of_mem p h))
  obtain ⟨_,M,_,_,_,_,hGerm,hGerm',hFixedM⟩ := exists_actual_outer_fermi_single_seam_germs_on_target
    γ hγ s R w hwSmooth hWDeck fixed t₀ n V hV hIV hVIn hBW hBWProtect hwJ hwOrigin hwOuter hOnly hStart hDer
  refine ⟨s,hs,A,M,w,t₀,n,hMove,hWDeck,ht₀,hStart,hEnd,hDer,hStrip,?_,?_,?_⟩
  · filter_upwards [hGerm] with t h
    exact (A.coverLift_followedBy M 1 (q t)).trans ((congrArg (fun v => M.coverLift (1,v)) (hMove t).symm).trans h)
  · filter_upwards [hGerm'] with t h
    exact (A.coverLift_followedBy M 1 (q t)).trans ((congrArg (fun v => M.coverLift (1,v)) (hMove t).symm).trans h)
  · intro i t x hx
    rw [A.coverLift_followedBy,hFixedA i t x hx,hFixedM i t x hx]

end WP.Spectral.RelativeGeodesic
