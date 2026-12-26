import Grid
import Initial
namespace Families
def remaining109 (j : ℕ) := j % 8 ∈ [0, 2, 4, 6] ∧ j % 27 ∈ [1, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 22, 23] ∧ j % 125 ∈ [0, 2, 5, 8, 10, 12, 16, 23, 25, 27, 30, 31, 33, 35, 42, 47, 48, 53, 56, 57, 66, 68, 69, 70, 72, 80, 82, 87, 90, 91, 92, 94, 95, 97, 102, 105, 108, 115, 116, 117, 120, 122, 123] ∧ j % 343 ∈ [1, 79, 88, 96, 173, 233, 246, 247, 249, 295, 320, 330, 341]
theorem branch109 (j : ℕ) (h : ¬ Has (base 109 + M*j)) : top ≤ base 109 + M*j ∧ remaining109 j := by
  have ge := le_of_not_gt (fun lt => h (starts start109 j lt))
  exact ⟨ge, user109b8 j ge h, user109b27 j ge h, user109b125 j ge h, user109b343 j ge h⟩
def remaining173 (j : ℕ) := j % 8 ∈ [0, 4, 5, 6] ∧ j % 27 ∈ [2, 5, 6, 8, 12, 14, 19, 23, 24, 25, 26] ∧ j % 125 ∈ [1, 2, 4, 6, 10, 11, 12, 13, 14, 18, 23, 26, 27, 30, 37, 40, 44, 46, 48, 49, 51, 52, 54, 55, 60, 61, 63, 65, 71, 76, 77, 79, 85, 86, 87, 89, 90, 94, 98, 101, 102, 104, 106, 110, 111, 114, 115, 119, 121, 123] ∧ j % 343 ∈ [14, 31, 45, 57, 72, 129, 150, 164, 178, 199, 219, 243, 317, 318, 332, 334]
theorem branch173 (j : ℕ) (h : ¬ Has (base 173 + M*j)) : top ≤ base 173 + M*j ∧ remaining173 j := by
  have ge := le_of_not_gt (fun lt => h (starts start173 j lt))
  exact ⟨ge, user173b8 j ge h, user173b27 j ge h, user173b125 j ge h, user173b343 j ge h⟩
def remaining234 (j : ℕ) := j % 8 ∈ [1, 2, 3, 4, 6, 7] ∧ j % 27 ∈ [1, 3, 5, 6, 11, 12, 16, 17, 18, 19, 20, 22, 23, 25, 26] ∧ j % 125 ∈ [1, 4, 7, 9, 10, 14, 16, 19, 22, 23, 29, 32, 35, 39, 40, 43, 44, 45, 47, 48, 49, 55, 57, 68, 69, 70, 73, 74, 76, 77, 79, 80, 82, 85, 88, 89, 90, 94, 99, 101, 102, 104, 105, 109, 110, 112, 113, 119, 120] ∧ j % 343 ∈ [36, 45, 53, 105, 130, 203, 204, 206, 219, 249, 252, 277, 287, 298, 301]
theorem branch234 (j : ℕ) (h : ¬ Has (base 234 + M*j)) : top ≤ base 234 + M*j ∧ remaining234 j := by
  have ge := le_of_not_gt (fun lt => h (starts start234 j lt))
  exact ⟨ge, user234b8 j ge h, user234b27 j ge h, user234b125 j ge h, user234b343 j ge h⟩
def remaining359 (j : ℕ) := j % 8 ∈ [0, 1, 5, 7] ∧ j % 27 ∈ [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 13, 15, 21, 26] ∧ j % 125 ∈ [0, 1, 2, 3, 8, 10, 11, 14, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 41, 42, 43, 47, 52, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 72, 73, 78, 79, 82, 84, 85, 87, 88, 92, 94, 97, 99, 100, 101, 102, 103, 107, 110, 111, 113, 118, 121, 122] ∧ j % 343 ∈ [2, 10, 62, 87, 101, 147, 160, 161, 163, 206, 209, 234, 244, 255, 277, 336]
theorem branch359 (j : ℕ) (h : ¬ Has (base 359 + M*j)) : top ≤ base 359 + M*j ∧ remaining359 j := by
  have ge := le_of_not_gt (fun lt => h (starts start359 j lt))
  exact ⟨ge, user359b8 j ge h, user359b27 j ge h, user359b125 j ge h, user359b343 j ge h⟩
def remaining373 (j : ℕ) := j % 8 ∈ [0, 1, 3, 5, 7] ∧ j % 27 ∈ [1, 2, 7, 8, 12, 13, 14, 15, 18, 19, 21, 22, 25] ∧ j % 125 ∈ [0, 1, 2, 5, 7, 10, 11, 13, 14, 18, 23, 25, 26, 27, 30, 31, 38, 40, 41, 44, 50, 51, 57, 59, 60, 63, 64, 66, 69, 73, 75, 77, 80, 81, 82, 85, 86, 89, 90, 94, 98, 105, 107, 109, 110, 111, 114, 115, 116, 123] ∧ j % 343 ∈ [13, 34, 37, 68, 100, 125, 151, 168, 181, 189, 194, 223, 258, 287, 315, 328, 336]
theorem branch373 (j : ℕ) (h : ¬ Has (base 373 + M*j)) : top ≤ base 373 + M*j ∧ remaining373 j := by
  have ge := le_of_not_gt (fun lt => h (starts start373 j lt))
  exact ⟨ge, user373b8 j ge h, user373b27 j ge h, user373b125 j ge h, user373b343 j ge h⟩
def remaining484 (j : ℕ) := j % 8 ∈ [1, 2, 3, 4, 6, 7] ∧ j % 27 ∈ [4, 5, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 23, 25, 26] ∧ j % 125 ∈ [0, 5, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 25, 26, 31, 32, 37, 38, 40, 41, 47, 50, 52, 53, 54, 55, 56, 63, 64, 66, 71, 74, 75, 76, 79, 80, 81, 86, 88, 92, 99, 100, 101, 104, 105, 106, 107, 108, 109, 111, 113, 114, 116, 117, 119, 121] ∧ j % 343 ∈ [19, 44, 58, 104, 117, 118, 120, 163, 166, 191, 201, 215, 234, 293, 302, 310]
theorem branch484 (j : ℕ) (h : ¬ Has (base 484 + M*j)) : top ≤ base 484 + M*j ∧ remaining484 j := by
  have ge := le_of_not_gt (fun lt => h (starts start484 j lt))
  exact ⟨ge, user484b8 j ge h, user484b27 j ge h, user484b125 j ge h, user484b343 j ge h⟩
def remaining734 (j : ℕ) := j % 8 ∈ [2, 3, 4, 5, 6] ∧ j % 27 ∈ [2, 3, 4, 5, 6, 8, 9, 11, 14, 15, 16, 19, 24, 25] ∧ j % 125 ∈ [6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 26, 27, 31, 36, 38, 39, 40, 41, 42, 45, 46, 47, 48, 49, 50, 56, 57, 62, 63, 66, 68, 69, 71, 72, 76, 78, 81, 83, 84, 85, 86, 87, 91, 94, 95, 97, 101, 102, 105, 106, 107, 109, 110, 111, 112, 117, 119, 123] ∧ j % 343 ∈ [18, 31, 34, 77, 80, 105, 115, 126, 129, 148, 207, 216, 224, 276, 301, 315]
theorem branch734 (j : ℕ) (h : ¬ Has (base 734 + M*j)) : top ≤ base 734 + M*j ∧ remaining734 j := by
  have ge := le_of_not_gt (fun lt => h (starts start734 j lt))
  exact ⟨ge, user734b8 j ge h, user734b27 j ge h, user734b125 j ge h, user734b343 j ge h⟩
def remaining773 (j : ℕ) := j % 8 ∈ [1, 3, 5, 6, 7] ∧ j % 27 ∈ [2, 3, 4, 6, 7, 12, 17, 20, 23, 26] ∧ j % 125 ∈ [1, 7, 10, 11, 16, 19, 20, 22, 23, 24, 25, 26, 31, 33, 37, 38, 49, 50, 51, 56, 57, 58, 61, 62, 63, 72, 73, 74, 75, 76, 85, 86, 87, 88, 94, 95, 97, 98, 99, 100, 101, 106, 111, 112, 113, 116, 120, 123, 124] ∧ j % 343 ∈ [31, 42, 43, 56, 78, 82, 105, 125, 140, 154, 189, 203, 241, 259, 287, 308, 342]
theorem branch773 (j : ℕ) (h : ¬ Has (base 773 + M*j)) : top ≤ base 773 + M*j ∧ remaining773 j := by
  have ge := le_of_not_gt (fun lt => h (starts start773 j lt))
  exact ⟨ge, user773b8 j ge h, user773b27 j ge h, user773b125 j ge h, user773b343 j ge h⟩
def remaining973 (j : ℕ) := j % 8 ∈ [0, 1, 2, 4, 6] ∧ j % 27 ∈ [2, 6, 7, 8, 12, 13, 15, 18, 19, 20, 22, 23] ∧ j % 125 ∈ [1, 4, 6, 8, 13, 14, 17, 20, 21, 22, 24, 25, 26, 29, 31, 32, 37, 38, 41, 42, 43, 46, 47, 49, 50, 51, 54, 58, 62, 63, 64, 66, 67, 74, 75, 76, 79, 81, 82, 83, 86, 87, 89, 92, 95, 100, 104, 106, 107, 108, 111, 112, 114, 116, 118, 120, 121, 122] ∧ j % 343 ∈ [26, 43, 53, 102, 105, 136, 145, 168, 179, 180, 193, 196, 236, 239, 242, 250, 262, 271, 277, 288, 291, 326, 340]
theorem branch973 (j : ℕ) (h : ¬ Has (base 973 + M*j)) : top ≤ base 973 + M*j ∧ remaining973 j := by
  have ge := le_of_not_gt (fun lt => h (starts start973 j lt))
  exact ⟨ge, user973b8 j ge h, user973b27 j ge h, user973b125 j ge h, user973b343 j ge h⟩
def leftover (r j : ℕ) : Prop := (r = 109 ∧ remaining109 j) ∨ (r = 173 ∧ remaining173 j) ∨ (r = 234 ∧ remaining234 j) ∨ (r = 359 ∧ remaining359 j) ∨ (r = 373 ∧ remaining373 j) ∨ (r = 484 ∧ remaining484 j) ∨ (r = 734 ∧ remaining734 j) ∨ (r = 773 ∧ remaining773 j) ∨ (r = 973 ∧ remaining973 j)
theorem nine (r j : ℕ) (hr : r ∈ [109, 173, 234, 359, 373, 484, 734, 773, 973]) (hn : ¬Has (base r+M*j)) : top ≤ base r+M*j ∧ leftover r j := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have b := branch109 j hn
    exact ⟨b.1,by simpa [leftover] using b.2⟩
  · have b := branch173 j hn
    exact ⟨b.1,by simpa [leftover] using b.2⟩
  · have b := branch234 j hn
    exact ⟨b.1,by simpa [leftover] using b.2⟩
  · have b := branch359 j hn
    exact ⟨b.1,by simpa [leftover] using b.2⟩
  · have b := branch373 j hn
    exact ⟨b.1,by simpa [leftover] using b.2⟩
  · have b := branch484 j hn
    exact ⟨b.1,by simpa [leftover] using b.2⟩
  · have b := branch734 j hn
    exact ⟨b.1,by simpa [leftover] using b.2⟩
  · have b := branch773 j hn
    exact ⟨b.1,by simpa [leftover] using b.2⟩
  · have b := branch973 j hn
    exact ⟨b.1,by simpa [leftover] using b.2⟩
#print axioms nine
end Families
