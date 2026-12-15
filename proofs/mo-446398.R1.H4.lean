import OMAReductions.R_mo_446398_R1

-- Credit: @vavo
open OMA.S_mo_446398 MvPolynomial

private noncomputable def projectV : Poly →ₐ[ℤ] Poly :=
  aeval (fun i : Fin 3 => if i = 2 then 0 else X i)

private lemma project_diff (p : Poly) : v ∣ p - projectV p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [projectV]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul]
    by_cases h : i = 2
    · subst i
      simp [projectV, v]
    · have hx : projectV (X i) = X i := by simp [projectV,h]
      rw [hx, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

private lemma gen_le {a b c : Poly} {I : Ideal Poly} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    Ideal.span {a,b,c} ≤ I := by
  apply Ideal.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl <;> assumption

private lemma rel {x : Poly} {I : Ideal Poly} (hx : x ∈ I) : x^2 - base*x ∈ I := by
  rw [sq]
  exact I.sub_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hx)

theorem OMA.solution : OMA.R_mo_446398_R1.H4 := by
  have t0 : base^2 ∈ totalIdeal := Ideal.subset_span (by simp)
  have t1 : u^2-base*u ∈ totalIdeal := Ideal.subset_span (by simp)
  have t2 : v^2-base*v ∈ totalIdeal := Ideal.subset_span (by simp)
  have t3 : u*v ∈ totalIdeal := Ideal.subset_span (by simp)
  have av : v ∈ surfaceA := Ideal.subset_span (by simp)
  have bu : u ∈ surfaceB := Ideal.subset_span (by simp)
  have a0 : base^2 ∈ surfaceA := Ideal.subset_span (by simp)
  have b0 : base^2 ∈ surfaceB := Ideal.subset_span (by simp)
  have a1 : u^2-base*u ∈ surfaceA := Ideal.subset_span (by simp)
  have b2 : v^2-base*v ∈ surfaceB := Ideal.subset_span (by simp)
  have pr : surfaceA ≤ totalIdeal.comap projectV := by
    apply gen_le <;> rw [Ideal.mem_comap]
    · simpa [projectV,base] using t0
    · simpa [projectV,base,u] using t1
    · simp [projectV,v]
  constructor
  · apply le_antisymm
    · intro p hp
      have ha : projectV p ∈ totalIdeal := pr hp.1
      obtain ⟨r,z,hz,hp'⟩ := Ideal.mem_span_insert.mp hp.2
      obtain ⟨s,w,hw,hz'⟩ := Ideal.mem_span_insert.mp hz
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hw
      subst p z w
      have proj : projectV u = u := by simp [projectV,u]
      have hbase : projectV base = base := by simp [projectV,base]
      have hv : projectV v = 0 := by simp [projectV,v]
      simp only [map_add,map_mul,map_pow,map_sub,proj,hbase,hv,zero_pow (by decide : 2 ≠ 0),
        mul_zero,sub_zero,zero_add] at ha
      have hu := totalIdeal.sub_mem ha (totalIdeal.mul_mem_left (projectV r) t0)
      rw [add_sub_cancel_left] at hu
      obtain ⟨d,hd⟩ := project_diff c
      have he : c*u = projectV c*u + d*(u*v) := by linear_combination u*hd
      rw [he]
      exact totalIdeal.add_mem (totalIdeal.mul_mem_left _ t0)
        (totalIdeal.add_mem (totalIdeal.mul_mem_left _ t2)
          (totalIdeal.add_mem hu (totalIdeal.mul_mem_left _ t3)))
    · apply Ideal.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact ⟨a0,b0⟩
      · exact ⟨a1,rel bu⟩
      · exact ⟨rel av,b2⟩
      · exact ⟨surfaceA.mul_mem_left _ av,surfaceB.mul_mem_right _ bu⟩
  · have s0 : base^2 ∈ sectionIdeal := Ideal.subset_span (by simp)
    have su : u ∈ sectionIdeal := Ideal.subset_span (by simp)
    have sv : v ∈ sectionIdeal := Ideal.subset_span (by simp)
    apply le_antisymm
    · exact sup_le (gen_le s0 (rel su) sv) (gen_le s0 (rel sv) su)
    · exact gen_le (Ideal.mem_sup_left a0) (Ideal.mem_sup_right bu) (Ideal.mem_sup_left av)
