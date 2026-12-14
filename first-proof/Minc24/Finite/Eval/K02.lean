/-
Kernel evaluation of the certificate checker for the orders 151 ≤ n < 229
(one `decide +kernel` per order; generated file).
-/
import Minc24.Finite.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Finite
namespace Eval

theorem c151 : checkOrder 151 = true := by decide +kernel
theorem c152 : checkOrder 152 = true := by decide +kernel
theorem c153 : checkOrder 153 = true := by decide +kernel
theorem c154 : checkOrder 154 = true := by decide +kernel
theorem c155 : checkOrder 155 = true := by decide +kernel
theorem c156 : checkOrder 156 = true := by decide +kernel
theorem c157 : checkOrder 157 = true := by decide +kernel
theorem c158 : checkOrder 158 = true := by decide +kernel
theorem c159 : checkOrder 159 = true := by decide +kernel
theorem c160 : checkOrder 160 = true := by decide +kernel
theorem c161 : checkOrder 161 = true := by decide +kernel
theorem c162 : checkOrder 162 = true := by decide +kernel
theorem c163 : checkOrder 163 = true := by decide +kernel
theorem c164 : checkOrder 164 = true := by decide +kernel
theorem c165 : checkOrder 165 = true := by decide +kernel
theorem c166 : checkOrder 166 = true := by decide +kernel
theorem c167 : checkOrder 167 = true := by decide +kernel
theorem c168 : checkOrder 168 = true := by decide +kernel
theorem c169 : checkOrder 169 = true := by decide +kernel
theorem c170 : checkOrder 170 = true := by decide +kernel
theorem c171 : checkOrder 171 = true := by decide +kernel
theorem c172 : checkOrder 172 = true := by decide +kernel
theorem c173 : checkOrder 173 = true := by decide +kernel
theorem c174 : checkOrder 174 = true := by decide +kernel
theorem c175 : checkOrder 175 = true := by decide +kernel
theorem c176 : checkOrder 176 = true := by decide +kernel
theorem c177 : checkOrder 177 = true := by decide +kernel
theorem c178 : checkOrder 178 = true := by decide +kernel
theorem c179 : checkOrder 179 = true := by decide +kernel
theorem c180 : checkOrder 180 = true := by decide +kernel
theorem c181 : checkOrder 181 = true := by decide +kernel
theorem c182 : checkOrder 182 = true := by decide +kernel
theorem c183 : checkOrder 183 = true := by decide +kernel
theorem c184 : checkOrder 184 = true := by decide +kernel
theorem c185 : checkOrder 185 = true := by decide +kernel
theorem c186 : checkOrder 186 = true := by decide +kernel
theorem c187 : checkOrder 187 = true := by decide +kernel
theorem c188 : checkOrder 188 = true := by decide +kernel
theorem c189 : checkOrder 189 = true := by decide +kernel
theorem c190 : checkOrder 190 = true := by decide +kernel
theorem c191 : checkOrder 191 = true := by decide +kernel
theorem c192 : checkOrder 192 = true := by decide +kernel
theorem c193 : checkOrder 193 = true := by decide +kernel
theorem c194 : checkOrder 194 = true := by decide +kernel
theorem c195 : checkOrder 195 = true := by decide +kernel
theorem c196 : checkOrder 196 = true := by decide +kernel
theorem c197 : checkOrder 197 = true := by decide +kernel
theorem c198 : checkOrder 198 = true := by decide +kernel
theorem c199 : checkOrder 199 = true := by decide +kernel
theorem c200 : checkOrder 200 = true := by decide +kernel
theorem c201 : checkOrder 201 = true := by decide +kernel
theorem c202 : checkOrder 202 = true := by decide +kernel
theorem c203 : checkOrder 203 = true := by decide +kernel
theorem c204 : checkOrder 204 = true := by decide +kernel
theorem c205 : checkOrder 205 = true := by decide +kernel
theorem c206 : checkOrder 206 = true := by decide +kernel
theorem c207 : checkOrder 207 = true := by decide +kernel
theorem c208 : checkOrder 208 = true := by decide +kernel
theorem c209 : checkOrder 209 = true := by decide +kernel
theorem c210 : checkOrder 210 = true := by decide +kernel
theorem c211 : checkOrder 211 = true := by decide +kernel
theorem c212 : checkOrder 212 = true := by decide +kernel
theorem c213 : checkOrder 213 = true := by decide +kernel
theorem c214 : checkOrder 214 = true := by decide +kernel
theorem c215 : checkOrder 215 = true := by decide +kernel
theorem c216 : checkOrder 216 = true := by decide +kernel
theorem c217 : checkOrder 217 = true := by decide +kernel
theorem c218 : checkOrder 218 = true := by decide +kernel
theorem c219 : checkOrder 219 = true := by decide +kernel
theorem c220 : checkOrder 220 = true := by decide +kernel
theorem c221 : checkOrder 221 = true := by decide +kernel
theorem c222 : checkOrder 222 = true := by decide +kernel
theorem c223 : checkOrder 223 = true := by decide +kernel
theorem c224 : checkOrder 224 = true := by decide +kernel
theorem c225 : checkOrder 225 = true := by decide +kernel
theorem c226 : checkOrder 226 = true := by decide +kernel
theorem c227 : checkOrder 227 = true := by decide +kernel
theorem c228 : checkOrder 228 = true := by decide +kernel

theorem all_151_229 (n : ℕ) (h1 : 151 ≤ n) (h2 : n < 229) : checkOrder n = true := by
  interval_cases n
  · exact c151
  · exact c152
  · exact c153
  · exact c154
  · exact c155
  · exact c156
  · exact c157
  · exact c158
  · exact c159
  · exact c160
  · exact c161
  · exact c162
  · exact c163
  · exact c164
  · exact c165
  · exact c166
  · exact c167
  · exact c168
  · exact c169
  · exact c170
  · exact c171
  · exact c172
  · exact c173
  · exact c174
  · exact c175
  · exact c176
  · exact c177
  · exact c178
  · exact c179
  · exact c180
  · exact c181
  · exact c182
  · exact c183
  · exact c184
  · exact c185
  · exact c186
  · exact c187
  · exact c188
  · exact c189
  · exact c190
  · exact c191
  · exact c192
  · exact c193
  · exact c194
  · exact c195
  · exact c196
  · exact c197
  · exact c198
  · exact c199
  · exact c200
  · exact c201
  · exact c202
  · exact c203
  · exact c204
  · exact c205
  · exact c206
  · exact c207
  · exact c208
  · exact c209
  · exact c210
  · exact c211
  · exact c212
  · exact c213
  · exact c214
  · exact c215
  · exact c216
  · exact c217
  · exact c218
  · exact c219
  · exact c220
  · exact c221
  · exact c222
  · exact c223
  · exact c224
  · exact c225
  · exact c226
  · exact c227
  · exact c228

end Eval
end Finite
end Minc24
