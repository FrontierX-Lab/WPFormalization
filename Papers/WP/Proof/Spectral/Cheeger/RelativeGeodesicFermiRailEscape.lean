import Math.Analysis.StablePolygonVertexMotion
import Math.Topology.PeriodicCrossingCount
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.Bornology
import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualSurfacePeriodicTrace
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiEarMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRoundedArc
import Papers.WP.Proof.Topology.PlanarPolygonRailPlacement

/-! The actual Fermi cut and covering motion past the rail, with the original crossing count. -/

section

/-! An original innermost cap can be surrounded by an open sheet in
which the projected physical rail has only its chosen Fermi lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Function Metric Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A clean literal innermost Fermi cap lies in a smaller open sheet
where a call to the physical rail occurs exactly on the chosen lift. -/
theorem exists_actual_single_fermi_rail_sheet
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (lift : C(unitInterval,ℍ)) (hlift : ∀ t, OrbitSurface.projection Γ (lift t) = f.map t)
    (γ : Γ) (hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (q : ℝ → ℍ) {r u v : ℝ}
    (hr : |r| < Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))) :
    let frame := conjugator γ hγ
    let p := fun s => frame • fermiPoint r s
    ∀ (g : Γ) (a b : ℝ) (K Ω : Set ℍ), IsCompact K → K ⊆ Ω → IsOpen Ω →
    ((g • q a = p u ∧ g • q b = p v) ∨ (g • q a = p v ∧ g • q b = p u)) →
    (∀ t ∈ Ioo a b, OrbitSurface.projection Γ (g • q t) ∉
      range (OrbitSurface.projection Γ ∘ p)) →
    frontier K = (fun t => g • q t) '' Icc a b ∪ p '' Icc u v →
    ∃ V : Set ℍ, IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧
      ∀ z ∈ V, OrbitSurface.projection Γ z ∈ range (OrbitSurface.projection Γ ∘ p) →
        (originalFermiSecantChart frame z).im = r := by
  let frame := conjugator γ hγ
  let p (s : ℝ) := frame • fermiPoint r s
  let π := OrbitSurface.projection Γ
  let ℓ := translationLength (γ : SL(2, ℝ))
  let ρ := Real.arsinh (1 / Real.sinh (ℓ / 2))
  let rail := range (π ∘ p)
  dsimp only
  intro g a b K Ω hK hInside hΩ hFeet hNoHit hFront
  let e := originalFermiSecantChart frame
  have hP (s : ℝ) : e (p s) = (⟨s,r⟩ : ℂ) := originalFermiSecantChart_point frame r s
  have hpc : Continuous p := by
    let c := Complex.equivRealProdCLM.symm
    have hpcEq : p = fun s => e.symm (c (s,r)) :=
      funext fun s => (e.symm_apply_eq.mpr (hP s).symm).symm
    rw [hpcEq]
    exact e.symm.continuous.comp (c.continuous.comp (continuous_id.prodMk continuous_const))
  have hEll : 0 < ℓ := translationLength_pos γ hγ
  have hShift (k : ℤ) (s : ℝ) : ((γ : SL(2,ℝ)) ^ k) • p s = p (s+(k:ℝ)*ℓ) := by
    have he := actual_frame_fermi_zpow (γ : SL(2,ℝ)) hγ k (r,s/ℓ)
    change ((γ : SL(2,ℝ)) ^ k) • p (ℓ*(s/ℓ)) = p (ℓ*(s/ℓ+(k:ℝ))) at he
    have h₀ : ℓ*(s/ℓ)=s := mul_div_cancel₀ s hEll.ne'
    rwa [mul_add,h₀,mul_comm ℓ (k:ℝ)] at he
  have hClosedRail : IsClosed rail := by
    have hCompact : IsCompact ((π ∘ p) '' Icc (0 : ℝ) ℓ) :=
      isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp hpc)
    have hEq : rail = (π ∘ p) '' Icc (0 : ℝ) ℓ := by
      apply Subset.antisymm _ (image_subset_range _ _)
      rintro _ ⟨s,rfl⟩
      let s₀ := toIcoMod hEll 0 s
      let k := toIcoDiv hEll 0 s
      have hs₀ : s₀ ∈ Ico (0 : ℝ) ℓ := by
        simpa only [zero_add] using toIcoMod_mem_Ico' hEll s
      have hsEq : s₀+(k:ℝ)*ℓ=s := by
        rw [←zsmul_eq_mul]
        exact toIcoMod_add_toIcoDiv_zsmul _ _ _
      have hDeck : π (((γ : SL(2,ℝ)) ^ k) • p s₀) = π (p s₀) :=
        OrbitSurface.projection_smul Γ (γ^k : Γ) (p s₀)
      rw [hShift k s₀,hsEq] at hDeck
      exact ⟨s₀,Ico_subset_Icc_self hs₀,hDeck.symm⟩
    exact hEq.symm ▸ hCompact.isClosed
  have hRadius (r' s : ℝ) :
      infDist (frame • fermiPoint r' s) (range (hyperbolicAxis γ hγ)) = |r'| := by
    have h := conjugated_fermi_axis_distance γ hγ ℓ r' (s/ℓ)
    rw [mul_div_cancel₀ s (translationLength_pos γ hγ).ne'] at h
    exact h
  have hSubRail (z : ℍ) (hz : π z ∈ rail) (hRadiusZ : |(e z).im| < ρ) :
      (e z).im = r := by
    obtain ⟨s,hs⟩ := hz
    obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ (p s) z).mp hs
    have hZ : infDist z (range (hyperbolicAxis γ hγ)) = |(e z).im| := by
      have he : frame • fermiPoint (e z).im (e z).re = z := by
        apply e.injective
        rw [originalFermiSecantChart_point]
      calc
        infDist z (range (hyperbolicAxis γ hγ)) =
            infDist (frame • fermiPoint (e z).im (e z).re) (range (hyperbolicAxis γ hγ)) :=
          congrArg (fun w => infDist w (range (hyperbolicAxis γ hγ))) he.symm
        _ = |(e z).im| := hRadius _ _
    obtain ⟨k,hk⟩ := simple_lift_collar_identification_is_power Γ f hf lift hlift γ hEnd hγ
      δ (p s) (by rw [hRadius r s]; exact hr) (by
        change infDist ((δ : Γ) • p s) _ < _
        rw [hδ,hZ]
        exact hRadiusZ)
    have hk' : (δ : SL(2,ℝ)) = (γ : SL(2,ℝ))^k := by
      simpa only [Subgroup.coe_zpow] using congrArg Subtype.val hk
    have h : p (s+(k:ℝ)*ℓ) = z := by
      rw [←hShift,←hk']
      exact hδ
    rw [←h,hP]
  have hPreserve (δ : Γ) (s t : ℝ) (hst : δ • p s = p t) :
      ∀ a, δ • p a ∈ range p := by
    obtain ⟨k,hk⟩ := simple_lift_collar_identification_is_power Γ f hf lift hlift γ hEnd hγ
      δ (p s) (by rw [hRadius r s]; exact hr) (by
        change infDist ((δ : Γ) • p s) _ < _
        rw [hst,hRadius r t]
        exact hr)
    have hk' : (δ : SL(2,ℝ)) = (γ : SL(2,ℝ))^k := by
      simpa only [Subgroup.coe_zpow] using congrArg Subtype.val hk
    intro a
    refine ⟨a+(k:ℝ)*ℓ,?_⟩
    rw [←hShift,←hk']
    rfl
  have hClosedK : IsClosed K := hK.isClosed
  have hCapSingle (z : ℍ) (hz : z ∈ K) (hR : π z ∈ rail) : z ∈ range p := by
    obtain ⟨s,hs⟩ := hR
    obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ (p s) z).mp hs
    let c (a : ℝ) : ℍ := δ • p a
    have hcs : c s = z := hδ
    by_contra hNo
    have hDisj : Disjoint (range c) (range p) := by
      apply disjoint_left.mpr
      rintro _ ⟨a,rfl⟩ ⟨b,hEq⟩
      exact hNo (hcs ▸ hPreserve δ a b hEq.symm s)
    have hNoFront : Disjoint (range c) (frontier K) := by
      apply disjoint_left.mpr
      rintro _ ⟨s',rfl⟩ ha
      rw [hFront] at ha
      rcases ha with ⟨t,ht,he⟩ | ⟨t,_,he⟩
      · by_cases h : t=a
        · subst t
          rcases hFeet with h | h <;> exact disjoint_left.mp hDisj (mem_range_self s')
            ⟨_,h.1.symm.trans he⟩
        by_cases h' : t=b
        · subst t
          rcases hFeet with h | h <;> exact disjoint_left.mp hDisj (mem_range_self s')
            ⟨_,h.2.symm.trans he⟩
        change g • q t = δ • p s' at he
        have hHit : π (g • q t) ∈ rail := by
          rw [he]
          exact ⟨s',(OrbitSurface.projection_smul Γ δ (p s')).symm⟩
        exact hNoHit t ⟨lt_of_le_of_ne ht.1 (fun h' => h h'.symm),
          lt_of_le_of_ne ht.2 h'⟩ hHit
      · exact disjoint_left.mp hDisj (mem_range_self s') ⟨t,he⟩
    have hc : Continuous c := (continuous_const_smul (δ : SL(2, ℝ))).comp hpc
    have hPre := (isConnected_range hc).isPreconnected
    have hCoverage : range c ⊆ interior K ∪ Kᶜ := by
      intro x hx
      by_cases hE : x ∈ K
      · exact Or.inl (by
          by_contra hN
          exact disjoint_left.mp hNoFront hx ⟨subset_closure hE,hN⟩)
      · exact Or.inr hE
    have hNoCompact : ¬ range c ⊆ K := by
      intro hAll
      let l (w : ℍ) := (e (δ⁻¹ • w)).re
      have hLC : Continuous l :=
        Complex.continuous_re.comp (e.continuous.comp (continuous_const_smul (δ⁻¹ : Γ)))
      have hImage : l '' K = univ := by
        apply Subset.antisymm (subset_univ _)
        intro a _
        refine ⟨c a,hAll (mem_range_self a),?_⟩
        change (e (δ⁻¹ • (δ • p a))).re = a
        rw [inv_smul_smul,hP]
      have hBd := (hK.image hLC).isBounded
      rw [hImage] at hBd
      obtain ⟨m,hm⟩ := (isBounded_iff_bddBelow_bddAbove.mp hBd).2
      exact (lt_add_one m).not_ge (hm (mem_univ (m+1)))
    have hOut : range c ⊆ Kᶜ :=
      (hPre.subset_or_subset isOpen_interior hClosedK.isOpen_compl
        (disjoint_compl_right_iff_subset.mpr interior_subset) hCoverage).resolve_left
        (fun h => hNoCompact (h.trans interior_subset))
    exact hOut ⟨s,hcs⟩ hz
  let B := {x : ℍ | |(e x).im| < ρ}
  let U := B ∪ π ⁻¹' railᶜ
  refine ⟨Ω ∩ U,hΩ.inter ((isOpen_lt (Complex.continuous_im.comp e.continuous).abs continuous_const).union
    (hClosedRail.isOpen_compl.preimage (OrbitSurface.continuous_projection Γ))),
    ?_,inter_subset_left,?_⟩
  · intro z hz
    refine ⟨hInside hz,?_⟩
    by_cases h : π z ∈ rail
    · obtain ⟨s,rfl⟩ := hCapSingle z hz h
      exact Or.inl (by change |(e (p s)).im| < ρ; rw [hP]; exact hr)
    · exact Or.inr h
  · intro z hz h
    rcases hz.2 with hr' | h'
    · exact hSubRail z h hr'
    exact (h' h).elim


end WP.Spectral.RelativeGeodesic

end

section

/-! The actual cut motion can continue past the rail, choosing its
rounding radius after the strict clearance of the final polygon. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Function Metric Set Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

private theorem escape_fermi_lineMap (p q : ℂ) (s : ℝ) :
    AffineMap.lineMap p q s = p+s • (q-p) := by
  rw [AffineMap.lineMap_apply_module]
  module

private theorem escape_fermi_time_lineMap (p q : ℂ) (x a b : ℝ) :
    AffineMap.lineMap p q ((x-a)/(b-a)) = p+(x-a) • ((b-a)⁻¹ • (q-p)) := by
  rw [escape_fermi_lineMap,smul_smul,div_eq_mul_inv]

/-- The same original sheet supports the timed ear motion and a final
small vertex phase past the physical rail. Its smooth terminal arc
stays on the strict opposite side, with the protected lifts fixed. -/
theorem exists_actual_cut_motion_of_timed_fermi_polygon_past_rail
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (P : PolygonWithBase) (hGP : ClosedPolygon.AllTriplesNoncollinear P.polygon)
    (PArc : TimedPolygonArc t n P)
    (hFirst : 1 < PArc.slots 0) (hLast : PArc.slots (P.size+2) < n)
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V))
    (L : ℂ →L[ℝ] ℝ) (u : ℂ) (hu : 0 < L u) (r : ℝ) :
    let e := originalFermiSecantChart frame
    let J := Icc (t 0) (t (n+1))
    let a := t (PArc.slots 0)
    let b := t (PArc.slots (P.size+2))
    MapsTo PArc.arc J (e '' V) →
    closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' (e '' V) →
    L (PArc.arc a) = r → L (PArc.arc b) = r →
    (∀ x ∈ J, x ∉ Icc a b → L (PArc.arc x) < r) →
    ∃ (A : CompactCutIsotopy Γ C) (F : ℝ × ℝ → ℂ), ContDiff ℝ ∞ F ∧
      (∀ x ∈ J, ‖F (0,x)-PArc.arc x‖ ≤ η ∧ F (1,x) ∈ e '' V ∧ L (F (1,x)) < r) ∧
      (∀ (s : unitInterval), InjOn (fun x => F (s.val,x)) J) ∧
      (∀ u x, x ∉ OrbitSurface.projection Γ '' V → A.map u x = x) ∧
      (∀ x ∈ J, A.coverLift (1,e.symm (F (0,x))) = e.symm (F (1,x))) ∧
      ∀ (u : unitInterval) z, z ∈ fixed → A.coverLift (u,z) = z := by
  let e := originalFermiSecantChart frame
  let U := e '' V
  let J := Icc (t 0) (t (n+1))
  let a := t (PArc.slots 0)
  let b := t (PArc.slots (P.size+2))
  dsimp only
  intro hArc hPolygon hA hB hBelow
  have hU : IsOpen U := e.isOpenMap _ hV
  have hEnd (j : ℕ) (hj : j ≤ n+1) : t j ∈ J :=
    ⟨ht.monotone (Nat.zero_le _),ht.monotone hj⟩
  obtain ⟨q,W,hSteps,hChord,hOff⟩ :=
    exists_timed_polygon_base_chord t ht n U P hGP PArc hArc hPolygon
  obtain ⟨hq,hqInj,hqIn,hqFine⟩ :=
    timed_polygon_base_chord_properties t ht n U P PArc q W hSteps hChord hOff
  have hWeak (x : ℝ) (hx : x ∈ J) : L (q x) ≤ r := by
    by_cases h : x ∈ Icc a b
    · rw [hChord x h,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,hA,hB]
      simp only [smul_eq_mul]
      linarith
    rw [hOff x (fun h' => h (Ioo_subset_Icc_self h'))]
    exact (hBelow x hx h).le
  let tail : Set ℕ := {0,1,n,n+1}
  have hTailOut (j : ℕ) (hj : j ∈ tail) : t j ∉ Icc a b := by
    change j=0 ∨ j=1 ∨ j=n ∨ j=n+1 at hj
    rcases hj with h | h | h | h
    · exact fun h' => (ht (by change j < PArc.slots 0; omega)).not_ge h'.1
    · exact fun h' => (ht (by change j < PArc.slots 0; omega)).not_ge h'.1
    · exact fun h' => (ht (by change PArc.slots (P.size+2) < j; omega)).not_ge h'.2
    · exact fun h' => (ht (by change PArc.slots (P.size+2) < j; omega)).not_ge h'.2
  have hTailRail (j : ℕ) (hj : j ≤ n+1) (hTail : j ∈ tail) : L (q (t j)) < r := by
    have hOut := hTailOut j hTail
    rw [hOff _ (fun h' => hOut (Ioo_subset_Icc_self h'))]
    exact hBelow _ (hEnd j hj) hOut
  obtain ⟨q',hq',hFixedTail,hq'Fine,hStrict,hEscape⟩ :=
    exists_stable_rail_escape_vertex_phase t ht n hn q hq hqInj hqFine U hU hqIn L u hu r
      hWeak tail hTailRail hd hη hGap
  let S := U ∩ {z : ℂ | L z < r}
  have hS : IsOpen S := hU.inter (isOpen_lt L.continuous continuous_const)
  have hFinalMaps : MapsTo q' J U := by
    simpa only [AffineMap.lineMap_apply_one] using (hEscape 1 ⟨zero_le_one,le_rfl⟩).2.1
  have hCompact : IsCompact (q' '' J) := isCompact_Icc.image hq'
  have hQInto : q' '' J ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hFinalMaps hx,(hStrict x hx).1⟩
  obtain ⟨ρ,hρ,hClear⟩ := hCompact.exists_thickening_subset_open hS hQInto
  let η' := min η (ρ/2)
  have hη' : 0 < η' := lt_min hη (half_pos hρ)
  have hηlt : η' < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  let W' (i j : ℕ) := if i ≤ W.steps then W.arcs i (t j) else q' (t j)
  have hw (i : ℕ) (hi : i ≤ W.steps) (j : ℕ) : W' i j = W.arcs i (t j) := ite_eq_left hi
  have hw' (j : ℕ) : W' (W.steps+1) j = q' (t j) := ite_eq_right (by omega)
  have hTailW (j : ℕ) (hj : j ∈ tail) (i : ℕ) (hi : i ≤ W.steps+1) :
      W' i j = W' 0 j := by
    have hj' : j ≤ n+1 := by
      change j=0 ∨ j=1 ∨ j=n ∨ j=n+1 at hj
      rcases hj with h|h|h|h <;> omega
    have hSame : t j ∉ Ioo a b := fun h => hTailOut j hj (Ioo_subset_Icc_self h)
    rw [hw 0 (Nat.zero_le _) j,W.start]
    by_cases h : i ≤ W.steps
    · rw [hw i h j]
      exact W.fixed i h hSame
    have he : i = W.steps+1 := by omega
    rw [he,hw' j,hFixedTail j hj' hj]
    exact hOff _ hSame
  obtain ⟨A,F,hF,hClose,hSimple,hFix,hMove,hKeep⟩ :=
    exists_actual_cut_motion_of_finite_fermi_vertex_schedule
      V hV hInj hInside frame t ht n hn W' (W.steps+1) (by omega) hd hη' hGap hTailW fixed hFixed
      (fun i hi s hs => by
        by_cases h : i < W.steps
        · obtain ⟨g,hg,hMap,hCell⟩ := W.safe i h s hs
          refine ⟨g,hg,hMap,?_⟩
          intro j hj x hx
          rw [hCell j hj x hx,escape_fermi_time_lineMap,escape_fermi_lineMap,escape_fermi_lineMap]
          simp only [hw i h.le,hw (i+1) (Nat.succ_le_of_lt h)]
        have he : i = W.steps := by omega
        subst i
        let g (x : ℝ) := AffineMap.lineMap (q x) (q' x) s
        obtain ⟨hg,hMap,hCell⟩ := hEscape s hs
        refine ⟨g,hg,hMap,?_⟩
        intro j hj x hx
        have heq := hCell j hj x hx
        change g x = AffineMap.lineMap (g (t j)) (g (t (j+1))) _ at heq
        dsimp only
        change g x = _
        rw [heq,hw _ le_rfl,hw _ le_rfl,hw',hw',W.finish,escape_fermi_time_lineMap]
        unfold g
        rw [escape_fermi_lineMap,escape_fermi_lineMap])
  refine ⟨A,F,hF,?_,hSimple,hFix,hMove,hKeep⟩
  intro x hx
  obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
  have hN : j ≤ n := by omega
  have h := hClose j hN x hx'
  dsimp only at h
  rw [hw 0 (Nat.zero_le _) j,hw 0 (Nat.zero_le _) (j+1),hw' j,hw' (j+1),W.start,
    ←escape_fermi_time_lineMap,←escape_fermi_time_lineMap,
    ←PArc.fineCell j hN x hx',←hq'Fine j hN x hx'] at h
  refine ⟨h.1.trans (min_le_left _ _),?_⟩
  change F (1,x) ∈ S
  apply hClear (ball_subset_thickening (mem_image_of_mem q' hx) ρ ?_)
  rw [mem_ball,dist_eq_norm]
  exact h.2.trans_lt hηlt


end WP.Spectral.RelativeGeodesic

end

section

/-! Pass the removal of an actual projected rail from one original
short lifted arc to the crossing count in the original based period. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

open Function Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The strict chart side excludes the projected physical rail in the given sheet. -/
theorem not_mem_actual_projected_rail_of_chart_strict_side
    (V : Set ℍ) (e : ℍ ≃ₜ ℂ) (rail : Set (OrbitSurface Γ))
    (L : ℂ →L[ℝ] ℝ) (r : ℝ)
    (hRail : ∀ z ∈ V, OrbitSurface.projection Γ z ∈ rail → L (e z) = r)
    (z : ℂ) (hV : z ∈ e '' V) (hz : L z < r) :
    OrbitSurface.projection Γ (e.symm z) ∉ rail := by
  intro h
  obtain ⟨w,hw,he⟩ := hV
  have hIn : e.symm z ∈ V := by
    rw [←he,Homeomorph.symm_apply_apply]
    exact hw
  have H := hRail _ hIn h
  change L (e (e.symm z)) = r at H
  rw [e.apply_symm_apply] at H
  exact hz.ne H

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Strict passage to the other side inside the single-rail sheet
excludes the literal projection to the old physical rail. -/
theorem not_mem_actual_projected_rail_of_strict_side
    (V : Set ℍ) (frame : SL(2, ℝ)) (rail : Set (OrbitSurface Γ))
    (L : ℂ →L[ℝ] ℝ) (r : ℝ)
    (hRail : ∀ z ∈ V, OrbitSurface.projection Γ z ∈ rail → L (originalFermiSecantChart frame z) = r)
    (z : ℂ) (hV : z ∈ originalFermiSecantChart frame '' V) (hz : L z < r) :
    OrbitSurface.projection Γ ((originalFermiSecantChart frame).symm z) ∉ rail :=
  not_mem_actual_projected_rail_of_chart_strict_side V (originalFermiSecantChart frame)
    rail L r hRail z hV hz

/-- Count the remaining actual period crossings after clearing a charted return. -/
theorem ncard_actual_rail_crossings_after_charted_cut_motion
    (V : Set ℍ) (e : ℍ ≃ₜ ℂ) (q : ℝ → ℍ)
    (hPeriod : Periodic (OrbitSurface.projection Γ ∘ q) 1)
    (rail : Set (OrbitSurface Γ))
    {a u v b : ℝ} (huv : u < v) (hShort : b < a + 1)
    (A : CompactCutIsotopy Γ C) (F : ℝ × ℝ → ℂ)
    (hNoChange : ∀ x ∉ OrbitSurface.projection Γ '' V, A.map (1 : ℝ) x = x)
    (hOutside : Disjoint (OrbitSurface.projection Γ '' V)
      ((OrbitSurface.projection Γ ∘ q) '' Icc b (a+1))) :
    let π := OrbitSurface.projection Γ
    let E := (π ∘ q) ⁻¹' rail
    let E' := (A.map 1 ∘ π ∘ q) ⁻¹' rail
    (Ico (0 : ℝ) 1 ∩ E).Finite →
    E ∩ Icc a b = {u,v} →
    (∀ x ∈ Icc a b, π (e.symm (F (0,x))) = π (q x)) →
    (∀ x ∈ Icc a b, A.coverLift (1,e.symm (F (0,x))) = e.symm (F (1,x))) →
    (∀ x ∈ Icc a b, π (e.symm (F (1,x))) ∉ rail) →
    (Ico (0 : ℝ) 1 ∩ E').Finite ∧
      (Ico (0 : ℝ) 1 ∩ E').ncard + 2 = (Ico (0 : ℝ) 1 ∩ E).ncard := by
  let π := OrbitSurface.projection Γ
  let E := (π ∘ q) ⁻¹' rail
  let E' := (A.map 1 ∘ π ∘ q) ⁻¹' rail
  dsimp only
  intro hFinite hOld hStart hMove hEnd
  have hE : Periodic (fun x => x ∈ E) 1 := by
    intro x
    change (π (q (x+1)) ∈ rail) = (π (q x) ∈ rail)
    exact congrArg (fun y => y ∈ rail) (hPeriod x)
  have hE' : Periodic (fun x => x ∈ E') 1 := by
    intro x
    change (A.map 1 (π (q (x+1))) ∈ rail) = (A.map 1 (π (q x)) ∈ rail)
    exact congrArg (fun y => A.map 1 y ∈ rail) (hPeriod x)
  have hNew : Disjoint E' (Icc a b) := by
    apply disjoint_left.mpr
    intro x hx hx'
    change A.map 1 (π (q x)) ∈ rail at hx
    have hEq : π (e.symm (F (1,x))) = A.map 1 (π (q x)) := by
      calc
        _ = π (A.coverLift (1,e.symm (F (0,x)))) := (congrArg π (hMove x hx')).symm
        _ = A.map 1 (π (e.symm (F (0,x)))) := A.coverLift_projected 1 _
        _ = _ := congrArg (A.map 1) (hStart x hx')
    apply hEnd x hx'
    change π (e.symm (F (1,x))) ∈ rail
    rw [hEq]
    exact hx
  refine ncard_periodic_crossings_after_removing_two E E' hE hE' hFinite huv hShort hOld hNew ?_
  intro x hx hOut
  have hb : b ≤ x := le_of_not_gt (fun h => hOut ⟨hx.1,h.le⟩)
  have hx' : π (q x) ∉ π '' V :=
    fun h => disjoint_left.mp hOutside h (mem_image_of_mem (π ∘ q) ⟨hb,hx.2.le⟩)
  change A.map 1 (π (q x)) ∈ rail ↔ π (q x) ∈ rail
  rw [hNoChange _ hx']

/-- Surface avoidance of the final arc removes both crossings in the
same original projected period. The genuine support keeps all other
crossings in that period, including if the active interval straddles
the original parameter seam. The short test window can extend beyond
the smaller motion sheet so that it includes both unchanged outer margins. -/
theorem ncard_actual_fermi_rail_crossings_after_cut_motion
    (V : Set ℍ) (frame : SL(2, ℝ)) (q : ℝ → ℍ)
    (hPeriod : Periodic (OrbitSurface.projection Γ ∘ q) 1)
    (rail : Set (OrbitSurface Γ))
    {a u v b : ℝ} (huv : u < v) (hShort : b < a + 1)
    (A : CompactCutIsotopy Γ C) (F : ℝ × ℝ → ℂ)
    (hNoChange : ∀ x ∉ OrbitSurface.projection Γ '' V, A.map (1 : ℝ) x = x)
    (hOutside : Disjoint (OrbitSurface.projection Γ '' V)
      ((OrbitSurface.projection Γ ∘ q) '' Icc b (a+1))) :
    let e := originalFermiSecantChart frame
    let π := OrbitSurface.projection Γ
    let E := (π ∘ q) ⁻¹' rail
    let E' := (A.map 1 ∘ π ∘ q) ⁻¹' rail
    (Ico (0 : ℝ) 1 ∩ E).Finite →
    E ∩ Icc a b = {u,v} →
    (∀ x ∈ Icc a b, π (e.symm (F (0,x))) = π (q x)) →
    (∀ x ∈ Icc a b, A.coverLift (1,e.symm (F (0,x))) = e.symm (F (1,x))) →
    (∀ x ∈ Icc a b, π (e.symm (F (1,x))) ∉ rail) →
    (Ico (0 : ℝ) 1 ∩ E').Finite ∧
      (Ico (0 : ℝ) 1 ∩ E').ncard + 2 = (Ico (0 : ℝ) 1 ∩ E).ncard :=
  ncard_actual_rail_crossings_after_charted_cut_motion V (originalFermiSecantChart frame)
    q hPeriod rail huv hShort A F hNoChange hOutside


end WP.Spectral.RelativeGeodesic

end
