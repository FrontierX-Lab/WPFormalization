import Papers.WP.Proof.Analysis.Painleve.CCH.Note9TerminalFullDomain

/-! The same seven pieces have genuine full-domain roots, parameter/time jets and joins. -/
noncomputable section
namespace WP.Analysis.PainleveNote9FullDomain
open Complex Set Filter Metric MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveNativeContourVariation
open scoped Topology

def fullPieceCoordinate (i : Fin 7) (p : ℝ) : ℂ :=
  Fin.lastCases (expandedArc 1 p) (fun j => note9Point j 1 p) i

def fullPieceVelocity (i : Fin 7) (p : ℝ) : ℂ :=
  Fin.lastCases (expandedPieceP true 1 p) (fun j => note9PointP j 1) i

def fullPieceRoot (i : Fin 7) (s : ℂ) (p : ℝ) : ℂ :=
  Fin.lastCases (expandedArcRoot s 1 p) (fun j => note9Root j s 1 p) i

@[simp] lemma fullPieceCoordinate_cast (j : Fin 6) (p : ℝ) :
    fullPieceCoordinate j.castSucc p = note9Point j 1 p := by simp [fullPieceCoordinate]
@[simp] lemma fullPieceCoordinate_last (p : ℝ) :
    fullPieceCoordinate (Fin.last 6) p = expandedArc 1 p := rfl
@[simp] lemma fullPieceVelocity_cast (j : Fin 6) (p : ℝ) :
    fullPieceVelocity j.castSucc p = note9PointP j 1 := by simp [fullPieceVelocity]
@[simp] lemma fullPieceVelocity_last (p : ℝ) :
    fullPieceVelocity (Fin.last 6) p = expandedPieceP true 1 p := rfl
@[simp] lemma fullPieceRoot_cast (j : Fin 6) (s : ℂ) (p : ℝ) :
    fullPieceRoot j.castSucc s p = note9Root j s 1 p := by simp [fullPieceRoot]
@[simp] lemma fullPieceRoot_last (s : ℂ) (p : ℝ) :
    fullPieceRoot (Fin.last 6) s p = expandedArcRoot s 1 p := rfl

lemma full_graph_cubic_im_pos (i : Fin 6) {s : ℂ} (hs : 0 < s.im)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 < (nativeCubic (note9Point i 1 p) s).im := by
  have h0 := note9Point_cubic_im_nonneg i 1 hp
  have he : nativeCubic (note9Point i 1 p) s = nativeCubic (note9Point i 1 p) 0 + s := by
    unfold nativeCubic
    ring
  rw [he, Complex.add_im]
  linarith

lemma full_graph_root_ne_zero (i : Fin 6) {s : ℂ} (hs : 0 < s.im)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : note9Root i s 1 p ≠ 0 := by
  intro he
  have hh := congrArg Complex.im (note9Root_square i s 1 p)
  rw [he, zero_pow (by norm_num), zero_im] at hh
  linarith [full_graph_cubic_im_pos i hs hp]

lemma full_graph_root_parameter_analytic (i : Fin 6) {s : ℂ} (hs : 0 < s.im)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : AnalyticAt ℂ (fun q => note9Root i q 1 p) s := by
  have hq : AnalyticAt ℂ (fun q => nativeCubic (note9Point i 1 p) q) s := by
    unfold nativeCubic
    fun_prop
  exact ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _
    (Or.inr (full_graph_cubic_im_pos i hs hp).ne')).comp hq).neg

lemma terminal_reference_continuous : Continuous (expandedReferenceRoot 1) := by
  have hu : Continuous (expandedArc 1) := by
    unfold expandedArc lowerArcPhase
    fun_prop
  have hw : Continuous (expandedAuxRadicand 1) := by
    unfold expandedAuxRadicand
    fun_prop
  have hv : Continuous (expandedAuxRoot 1) := by
    unfold expandedAuxRoot
    apply Continuous.mul (by fun_prop)
    exact continuous_iff_continuousAt.mpr fun p =>
      (Complex.continuousAt_sqrt (Or.inl (expandedAuxRadicand_real_pos 1 p).le)).comp
        (f := expandedAuxRadicand 1) hw.continuousAt
  exact (hu.neg.mul hv).div_const _

lemma terminal_root_joint_continuous :
    ContinuousOn (fun v : ℂ × ℝ => expandedArcRoot v.1 1 v.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hu : Continuous (fun v : ℂ × ℝ => expandedArc 1 v.2) := by
    unfold expandedArc lowerArcPhase
    fun_prop
  have hq : Continuous (fun v : ℂ × ℝ => expandedRatio v.1 1 v.2) := by
    unfold expandedRatio nativeCubic
    exact ((((hu.pow 3).div_const 3).add (hu.pow 2)).add continuous_fst).div
      ((((hu.pow 3).div_const 3).add (hu.pow 2)).add continuous_const)
      (fun v => expanded_cubic_ne_zero 1 v.2)
  exact (terminal_reference_continuous.comp continuous_snd).continuousOn.mul
    (Complex.continuousOn_sqrt.comp hq.continuousOn
      (fun v hv => Or.inl (by linarith [terminal_ratio_lower hv.1 v.2])))

lemma full_graph_root_joint_continuous (i : Fin 6) :
    ContinuousOn (fun v : ℂ × ℝ => note9Root i v.1 1 v.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hP : Continuous (fun v : ℂ × ℝ => nativeCubic (note9Point i 1 v.2) v.1) := by
    unfold nativeCubic note9Point note9Real note9Height
    fun_prop
  exact (Complex.continuousOn_sqrt.comp hP.continuousOn
    (fun v hv => Or.inr (full_graph_cubic_im_pos i hv.1.1 hv.2).ne')).neg

lemma fullPieceRoot_square (i : Fin 7) (s : ℂ) (p : ℝ) :
    fullPieceRoot i s p ^ 2 = nativeCubic (fullPieceCoordinate i p) s := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact expandedArcRoot_square s 1 p
  · simpa only [fullPieceRoot_cast, fullPieceCoordinate_cast] using note9Root_square j s 1 p

lemma fullPieceRoot_ne_zero (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : fullPieceRoot i s p ≠ 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact terminal_root_ne_zero hs p
  · simpa only [fullPieceRoot_cast] using full_graph_root_ne_zero j hs.1 hp

lemma fullPieceRoot_parameter_analytic (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : AnalyticAt ℂ (fun q => fullPieceRoot i q p) s := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact terminal_root_parameter_analytic hs p
  · simpa only [fullPieceRoot_cast] using full_graph_root_parameter_analytic j hs.1 hp

lemma fullPieceRoot_joint_continuous (i : Fin 7) :
    ContinuousOn (fun v : ℂ × ℝ => fullPieceRoot i v.1 v.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact terminal_root_joint_continuous
  · simpa only [fullPieceRoot_cast] using full_graph_root_joint_continuous j

lemma fullPieceCoordinate_hasDerivAt (i : Fin 7) (p : ℝ) :
    HasDerivAt (fullPieceCoordinate i) (fullPieceVelocity i p) p := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (expanded_coordinate_jets true 1 p).2.1
  · have he : fullPieceCoordinate j.castSucc = note9Point j 1 :=
      funext (fullPieceCoordinate_cast j)
    rw [he, fullPieceVelocity_cast]
    exact (note9_coordinate_jets j 1 p).2.1

lemma fullPieceVelocity_continuous (i : Fin 7) : Continuous (fullPieceVelocity i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have he : fullPieceVelocity (Fin.last 6) = expandedPieceP true 1 :=
      funext fullPieceVelocity_last
    rw [he]
    have hc : Continuous (fun p : ℝ => (expandedRadius 1 : ℂ) *
        (-((Real.pi : ℂ) * I)) * lowerArcPhase (p : ℂ)) := by
      unfold lowerArcPhase
      fun_prop
    exact hc
  · have he : fullPieceVelocity j.castSucc = fun _ : ℝ => note9PointP j 1 :=
      funext (fullPieceVelocity_cast j)
    rw [he]
    exact continuous_const

/-- Complex parameter differentiation follows from the actual square, not a jet field. -/
lemma fullPieceRoot_parameter_hasDerivAt (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q => fullPieceRoot i q p) (1 / (2 * fullPieceRoot i s p)) s := by
  have hr := (fullPieceRoot_parameter_analytic i hs hp).differentiableAt.hasDerivAt
  have hP : HasDerivAt (fun q => nativeCubic (fullPieceCoordinate i p) q) 1 s := by
    unfold nativeCubic
    exact (hasDerivAt_id s).const_add _
  have he := (hr.pow 2).unique
    (hP.congr_of_eventuallyEq (Eventually.of_forall fun q => fullPieceRoot_square i q p))
  apply hr.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) (fullPieceRoot_ne_zero i hs hp))).mpr
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_comm, mul_left_comm, mul_assoc] using he

lemma terminal_root_time_differentiable {s : ℂ} (hs : s ∈ note9FullDomain) (p : ℝ) :
    DifferentiableAt ℝ (expandedArcRoot s 1) p := by
  have hu : DifferentiableAt ℝ (expandedArc 1) p :=
    (expanded_coordinate_jets true 1 p).2.1.differentiableAt
  have hw : DifferentiableAt ℝ (expandedAuxRadicand 1) p := by
    unfold expandedAuxRadicand
    fun_prop
  have ha : DifferentiableAt ℝ (expandedAuxRoot 1) p := by
    unfold expandedAuxRoot
    apply DifferentiableAt.mul (by fun_prop)
    exact ((Complex.differentiableAt_sqrt
      (Or.inl (expandedAuxRadicand_real_pos 1 p))).restrictScalars ℝ).comp p hw
  have hR : DifferentiableAt ℝ (expandedReferenceRoot 1) p := (hu.neg.mul ha).div_const _
  have hq : DifferentiableAt ℝ (fun y => expandedRatio s 1 y) p := by
    unfold expandedRatio nativeCubic
    exact ((((hu.pow 3).div_const 3).add (hu.pow 2)).add_const s).div
      ((((hu.pow 3).div_const 3).add (hu.pow 2)).add_const 0) (expanded_cubic_ne_zero 1 p)
  exact hR.mul (((Complex.differentiableAt_sqrt
    (Or.inl (by linarith [terminal_ratio_lower hs p]))).restrictScalars ℝ).comp p hq)

lemma full_graph_root_time_differentiable (i : Fin 6) {s : ℂ} (hs : 0 < s.im)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ (note9Root i s 1) p := by
  have hu := (note9_coordinate_jets i 1 p).2.1.differentiableAt
  have hq := ((((hu.pow 3).div_const 3).add (hu.pow 2)).add_const s)
  exact ((((Complex.differentiableAt_sqrt
    (Or.inr (full_graph_cubic_im_pos i hs hp).ne')).restrictScalars ℝ).comp p hq)).neg

lemma fullPieceRoot_time_hasDerivAt (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fullPieceRoot i s)
      ((fullPieceCoordinate i p ^ 2 + 2 * fullPieceCoordinate i p) * fullPieceVelocity i p /
        (2 * fullPieceRoot i s p)) p := by
  have hd : DifferentiableAt ℝ (fullPieceRoot i s) p := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact terminal_root_time_differentiable hs p
    · have he : fullPieceRoot j.castSucc s = note9Root j s 1 :=
        funext (fullPieceRoot_cast j s)
      rw [he]
      exact full_graph_root_time_differentiable j hs.1 hp
  exact actualRoot_hasDerivAt_of_square (fullPieceCoordinate_hasDerivAt i p) hd
    (fullPieceRoot_ne_zero i hs hp) (fullPieceRoot_square i s)

lemma full_note9_outer_glue {s : ℂ} (hs : s ∈ note9FullDomain) :
    note9Root 5 s 1 1 = expandedArcRoot s 1 0 ∧
      expandedArcRoot s 1 1 = note9Root 0 s 1 0 := by
  have he1 : note9Point 5 1 1 = expandedLine 1 1 := by
    rw [(note9Point_endpoints 5 1).2, (expanded_coordinates_endpoints 1).2.1]
    norm_num [note9Vertex, note9X, note9Y, expandedB, contourWeight_one]
  have he0 : expandedLine 1 0 = note9Point 0 1 0 := by
    rw [(expanded_coordinates_endpoints 1).1, (note9Point_endpoints 0 1).1]
    norm_num [note9Vertex, note9X, note9Y, expandedA, contourWeight_one]
  have h1 : note9Root 5 s 1 1 = expandedLineRoot s 1 1 :=
    congrArg (fun u => -sqrt (nativeCubic u s)) he1
  have h0 : expandedLineRoot s 1 0 = note9Root 0 s 1 0 :=
    congrArg (fun u => -sqrt (nativeCubic u s)) he0
  exact ⟨h1.trans (terminal_root_glue hs).1, (terminal_root_glue hs).2.trans h0⟩

/-- Actual endpoint cancellation, for every function of the same coordinate and root. -/
lemma fullPiece_endpoint_sum_zero {s : ℂ} (hs : s ∈ note9FullDomain) (F : ℂ → ℂ → ℂ) :
    ∑ i : Fin 7, (F (fullPieceCoordinate i 1) (fullPieceRoot i s 1) -
      F (fullPieceCoordinate i 0) (fullPieceRoot i s 0)) = 0 := by
  let V : Fin 7 → ℂ := fun j =>
    F (note9Vertex 1 j) (-sqrt (nativeCubic (note9Vertex 1 j) s))
  have he (i : Fin 6) : F (fullPieceCoordinate i.castSucc 1) (fullPieceRoot i.castSucc s 1) -
      F (fullPieceCoordinate i.castSucc 0) (fullPieceRoot i.castSucc s 0) =
        V i.succ - V i.castSucc := by
    simp only [fullPieceCoordinate_cast, fullPieceRoot_cast, note9Root, V,
      (note9Point_endpoints i 1).1, (note9Point_endpoints i 1).2]
  have hsum : ∑ i : Fin 6, (V i.succ - V i.castSucc) = V (Fin.last 6) - V 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 := Fin.sum_univ_succ V
    have h2 := Fin.sum_univ_castSucc V
    linear_combination h2 - h1
  rw [Fin.sum_univ_castSucc, show (∑ i : Fin 6,
      (F (fullPieceCoordinate i.castSucc 1) (fullPieceRoot i.castSucc s 1) -
        F (fullPieceCoordinate i.castSucc 0) (fullPieceRoot i.castSucc s 0))) =
      ∑ i : Fin 6, (V i.succ - V i.castSucc) by exact Finset.sum_congr rfl (fun i _ => he i),
    hsum]
  have houter := full_note9_outer_glue hs
  have hcoords : expandedArc 1 0 = note9Vertex 1 (Fin.last 6) ∧
      expandedArc 1 1 = note9Vertex 1 0 := by
    rw [(expanded_coordinates_endpoints 1).2.2.1, (expanded_coordinates_endpoints 1).2.2.2]
    norm_num [expandedB, expandedA, contourWeight_one, note9Vertex, note9X, note9Y]
  simp only [fullPieceCoordinate_last, fullPieceRoot_last, hcoords.1, hcoords.2]
  rw [houter.1.symm, houter.2]
  simp only [note9Root, (note9Point_endpoints 5 1).2, (note9Point_endpoints 0 1).1]
  change V (Fin.last 6) - V 0 + (V 0 - V (Fin.last 6)) = 0
  ring

def fullPieceFiberPoint (i : Fin 7) (s : ℂ) (hs : s ∈ note9FullDomain)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : lowerContourFiber s :=
  ⟨(fullPieceCoordinate i p, ((Real.sqrt 3 : ℝ) : ℂ) * fullPieceRoot i s p),
    lowerContour_regular_point _ _ _ (fullPieceRoot_square i s p)
      (fullPieceRoot_ne_zero i hs hp)⟩

end WP.Analysis.PainleveNote9FullDomain

