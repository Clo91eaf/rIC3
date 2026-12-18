# Full HWMCC 2025 bit-level safety runs

All rows compare a single-thread IC3 release build against `036f363`.
Each pair ran all 330 models once with a 60 s external deadline per process.
The totals include loading and preprocessing. A timeout costs 60 s. Ratios
use the baseline measured alongside each candidate on the shared Xeon host.
Concurrent jobs and other experiments introduce timing noise, especially near
the cutoff. We used the full set to guide subsequent changes, so these are
in-suite comparisons. They cannot establish performance on unseen designs.

| Candidate and raw data | Baseline solved | Candidate solved | Gained | Lost | Both timed out | Baseline seconds | Candidate seconds | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [039a6f2](results/all-60.csv) | 164 | 185 | 23 | 2 | 143 | 11196.09 | 9350.03 | 1.20× |
| [c65dd83](results/all-c65dd83-60.csv) | 167 | 202 | 36 | 1 | 127 | 11009.93 | 8362.40 | 1.32× |
| [799ad7d](results/all-799ad7d-60.csv) | 163 | 211 | 48 | 0 | 119 | 11164.84 | 7791.71 | 1.43× |
| [3851c61](results/all-3851c61-60.csv) | 162 | 214 | 53 | 1 | 115 | 11192.11 | 7625.07 | 1.47× |
| [f5087bc](results/all-f5087bc-60.csv) | 159 | 217 | 58 | 0 | 113 | 11367.40 | 7561.26 | 1.50× |
| [5c6c436](results/all-5c6c436-60.csv) | 162 | 221 | 60 | 1 | 108 | 11152.09 | 7283.60 | 1.53× |
| [1c892f6](results/all-1c892f6-60.csv) | 163 | 226 | 64 | 1 | 103 | 11169.81 | 7082.59 | 1.58× |
| [a55135a](results/all-a55135a-60.csv) | 166 | 228 | 63 | 1 | 101 | 11018.90 | 6893.47 | 1.60× |
| [c7efa62](results/all-c7efa62-60.csv) | 168 | 230 | 62 | 0 | 100 | 10969.36 | 6776.90 | 1.62× |
| [ceb2bf1](results/all-ceb2bf1-60.csv) | 163 | 231 | 68 | 0 | 99 | 11050.54 | 6800.29 | 1.63× |
| [bf3de48](results/all-bf3de48-60.csv) | 164 | 232 | 68 | 0 | 98 | 11106.00 | 6890.43 | 1.61× |
| [6ef8d39](results/all-6ef8d39-60.csv) | 163 | 234 | 71 | 0 | 96 | 11077.37 | 6716.12 | 1.65× |
| [12a5954](results/all-12a5954-60.csv) | 165 | 235 | 70 | 0 | 95 | 11072.09 | 6699.44 | 1.65× |
| [cbd1d9a](results/all-cbd1d9a-60.csv) | 161 | 237 | 76 | 0 | 93 | 11258.40 | 6504.76 | 1.73× |
| [df42786](results/all-df42786-60.csv) | 161 | 238 | 77 | 0 | 92 | 11175.96 | 6408.02 | 1.74× |
| [d2bb893](results/all-d2bb893-60.csv) | 161 | 240 | 79 | 0 | 90 | 11284.07 | 6429.26 | 1.76× |
| [9e426b2](results/all-9e426b2-60.csv) | 163 | 243 | 80 | 0 | 87 | 11158.93 | 6279.41 | 1.78× |
| [fd250e7](results/all-fd250e7-60.csv) | 161 | 244 | 83 | 0 | 86 | 11311.90 | 6319.87 | 1.79× |
| [7364c86](results/all-7364c86-60.csv) | 161 | 244 | 83 | 0 | 86 | 11226.35 | 6260.51 | 1.79× |
| [25f4a85](results/all-25f4a85-60.csv) | 163 | 250 | 87 | 0 | 80 | 11187.16 | 5911.96 | 1.89× |
| [a5b7276](results/all-a5b7276-60.csv) | 160 | 251 | 91 | 0 | 79 | 11406.53 | 6195.24 | 1.84× |
| [9afe26e](results/all-9afe26e-60.csv) | 161 | 252 | 91 | 0 | 78 | 11292.81 | 5811.22 | 1.94× |
| [865185f](results/all-865185f-60.csv) | 161 | 254 | 93 | 0 | 76 | 11309.73 | 5828.78 | 1.94× |
| [5947ee3](results/all-5947ee3-60.csv) | 160 | 255 | 95 | 0 | 75 | 11303.03 | 5746.82 | 1.97× |
| [71d7ff9](results/all-71d7ff9-60.csv) | 160 | 255 | 95 | 0 | 75 | 11310.44 | 5661.97 | 2.00× |
| [1ecf050](results/all-1ecf050-60.csv) | 162 | 254 | 92 | 0 | 76 | 11226.75 | 5549.74 | 2.02× |
| [cd9fa3c](results/all-cd9fa3c-60.csv) | 163 | 258 | 95 | 0 | 72 | 11102.32 | 5281.34 | 2.10× |
| [3913ba1](results/all-3913ba1-60.csv) | 160 | 251 | 94 | 3 | 76 | 11299.51 | 5870.72 | 1.92× |
| [bdedf8f](results/all-bdedf8f-60.csv) | 157 | 256 | 99 | 0 | 74 | 11525.04 | 5689.53 | 2.03× |
| [1d160e5](results/all-1d160e5-60.csv) | 162 | 260 | 98 | 0 | 70 | 11207.87 | 5228.38 | 2.14× |
| [fa5d0bb](results/all-fa5d0bb-60.csv) | 160 | 256 | 96 | 0 | 74 | 11437.68 | 5645.46 | 2.03× |
| [0be24b7](results/all-0be24b7-60.csv) | 162 | 261 | 99 | 0 | 69 | 11363.02 | 5379.91 | 2.11× |
| [20cc4dd](results/all-20cc4dd-60.csv) | 163 | 263 | 100 | 0 | 67 | 11193.42 | 5034.23 | 2.22× |
| [1bed30a](results/all-1bed30a-60.csv) | 161 | 263 | 102 | 0 | 67 | 11198.28 | 5025.08 | 2.23× |
| [fbde732](results/all-fbde732-60.csv) | 161 | 263 | 102 | 0 | 67 | 11241.84 | 5016.80 | 2.24× |
| [4d251b1](results/all-4d251b1-60.csv) | 161 | 264 | 103 | 0 | 66 | 11276.71 | 4998.92 | 2.26× |
| [ad294a7](results/all-ad294a7-60.csv) | 161 | 263 | 102 | 0 | 67 | 11246.73 | 5073.09 | 2.22× |
| [c3066e1](results/all-c3066e1-60.csv) | 162 | 265 | 103 | 0 | 65 | 11108.70 | 4797.50 | 2.32× |
| [042694b](results/all-042694b-60.csv) | 156 | 262 | 106 | 0 | 68 | 11609.47 | 5569.67 | 2.08× |
| [c40b9b5](results/all-c40b9b5-60.csv) | 164 | 267 | 103 | 0 | 63 | 11102.31 | 4643.66 | 2.39× |
| [101bc09](results/all-101bc09-60.csv) | 162 | 268 | 106 | 0 | 62 | 11164.41 | 4724.48 | 2.36× |
| [120d123](results/all-120d123-60.csv) | 161 | 267 | 106 | 0 | 63 | 11257.03 | 4809.11 | 2.34× |
| [a105175](results/all-a105175-60.csv) | 160 | 269 | 109 | 0 | 61 | 11205.32 | 4674.12 | 2.40× |
| [1ffe145](results/all-1ffe145-60.csv) | 163 | 272 | 109 | 0 | 58 | 11141.00 | 4558.06 | 2.44× |
| [eb60923](results/all-eb60923-60.csv) | 161 | 273 | 112 | 0 | 57 | 11106.74 | 4569.62 | 2.43× |
| [5e6f1ef](results/all-5e6f1ef-60.csv) | 162 | 272 | 110 | 0 | 58 | 11202.45 | 4504.08 | 2.49× |
| [0a8acff](results/all-0a8acff-60.csv) | 162 | 273 | 111 | 0 | 57 | 11245.71 | 4539.83 | 2.48× |
| [26129c8](results/all-26129c8-60.csv) | 162 | 274 | 112 | 0 | 56 | 11198.89 | 4464.81 | 2.51× |
| [60dcd3c](results/all-60dcd3c-60.csv) | 164 | 275 | 111 | 0 | 55 | 11144.09 | 4301.48 | 2.59× |
| [6151a96](results/all-6151a96-60.csv) | 163 | 274 | 111 | 0 | 56 | 11134.90 | 4289.27 | 2.60× |
| [50060f3](results/all-50060f3-60.csv) | 161 | 278 | 117 | 0 | 52 | 11270.06 | 4348.35 | 2.59× |
| [e61d637](results/all-e61d637-60.csv) | 164 | 275 | 111 | 0 | 55 | 11223.98 | 4388.67 | 2.56× |
| [37269d9](results/all-37269d9-60.csv) | 162 | 276 | 114 | 0 | 54 | 11311.18 | 4306.82 | 2.63× |
| [00737e8](results/all-00737e8-60.csv) | 163 | 278 | 115 | 0 | 52 | 11254.48 | 4169.07 | 2.70× |
| [b31f656](results/all-b31f656-60.csv) | 162 | 278 | 116 | 0 | 52 | 11249.95 | 4175.02 | 2.69× |
| [06bddf3](results/all-06bddf3-60.csv) | 162 | 281 | 119 | 0 | 49 | 11197.67 | 4061.52 | 2.76× |
| [35104cf](results/all-35104cf-60.csv) | 162 | 282 | 120 | 0 | 48 | 11186.50 | 4099.45 | 2.73× |
| [7cbefc8](results/all-7cbefc8-60.csv) | 162 | 281 | 119 | 0 | 49 | 11259.43 | 4355.92 | 2.58× |
| [6fb0d71](results/all-6fb0d71-60.csv) | 164 | 284 | 120 | 0 | 46 | 11097.21 | 3763.06 | 2.95× |
| [3874d11](results/all-3874d11-60.csv) | 161 | 285 | 124 | 0 | 45 | 11247.03 | 3901.00 | 2.88× |
| [2bd6b4b](results/all-2bd6b4b-60.csv) | 161 | 281 | 120 | 0 | 49 | 11328.60 | 4236.96 | 2.67× |
| [9c4ad72](results/all-9c4ad72-60.csv) | 159 | 285 | 126 | 0 | 45 | 11342.93 | 4078.51 | 2.78× |
| [df30dc6](results/all-df30dc6-60.csv) | 165 | 286 | 121 | 0 | 44 | 11046.42 | 3758.42 | 2.94× |
| [3c5910f](results/all-3c5910f-60.csv) | 164 | 286 | 122 | 0 | 44 | 11070.23 | 3705.29 | 2.99× |
| [9a8fdcf](results/all-9a8fdcf-60.csv) | 163 | 288 | 125 | 0 | 42 | 11159.17 | 3770.81 | 2.96× |
| [5c41f77](results/all-5c41f77-60.csv) | 166 | 290 | 124 | 0 | 40 | 11045.33 | 3477.76 | 3.18× |
| [212f7e1](results/all-212f7e1-60.csv) | 167 | 290 | 123 | 0 | 40 | 11056.99 | 3544.16 | 3.12× |
| [72a41af](results/all-72a41af-60.csv) | 164 | 290 | 126 | 0 | 40 | 11081.96 | 3631.72 | 3.05× |
| [f9e636f](results/all-f9e636f-60.csv) | 165 | 292 | 127 | 0 | 38 | 11104.69 | 3541.79 | 3.14× |
| [10678a9](results/all-10678a9-60.csv) | 162 | 291 | 129 | 0 | 39 | 11173.41 | 3616.69 | 3.09× |
| [4ebc070](results/all-4ebc070-60.csv) | 167 | 294 | 127 | 0 | 36 | 11004.46 | 3376.03 | 3.26× |
| [71dc724](results/all-71dc724-60.csv) | 164 | 294 | 130 | 0 | 36 | 11135.04 | 3494.89 | 3.19× |
| [eb74706](results/all-eb74706-60.csv) | 165 | 295 | 130 | 0 | 35 | 11067.12 | 3340.62 | 3.31× |
| [9ff1cb2](results/all-9ff1cb2-60.csv) | 162 | 297 | 135 | 0 | 33 | 11130.21 | 3347.51 | 3.32× |
| [86c0edb](results/all-86c0edb-60.csv) | 163 | 297 | 134 | 0 | 33 | 11111.36 | 3452.20 | 3.22× |
| [8fe568a](results/all-8fe568a-60.csv) | 164 | 299 | 135 | 0 | 31 | 11089.42 | 3300.86 | 3.36× |
| [385d7ca](results/all-385d7ca-60.csv) | 164 | 294 | 130 | 0 | 36 | 11082.01 | 3370.12 | 3.29× |
| [be8d97c](results/all-be8d97c-60.csv) | 165 | 300 | 135 | 0 | 30 | 11113.93 | 3331.52 | 3.34× |
| [f6c1a4d](results/all-f6c1a4d-60.csv) | 165 | 300 | 135 | 0 | 30 | 11062.32 | 3110.24 | 3.56× |
| [25ee8fd](results/all-25ee8fd-60.csv) | 164 | 302 | 138 | 0 | 28 | 11039.97 | 3070.33 | 3.60× |
| [5372159](results/all-5372159-60.csv) | 163 | 299 | 136 | 0 | 31 | 11130.71 | 3243.25 | 3.43× |
| [98dd741](results/all-98dd741-60.csv) | 163 | 299 | 136 | 0 | 31 | 11215.12 | 3359.46 | 3.34× |
| [a592099](results/all-a592099-60.csv) | 166 | 304 | 138 | 0 | 26 | 11045.40 | 2872.99 | 3.84× |
| [63725ca](results/all-63725ca-60.csv) | 168 | 304 | 136 | 0 | 26 | 11005.56 | 2812.40 | 3.91× |
| [9d66d5b](results/all-9d66d5b-60.csv) | 164 | 300 | 136 | 0 | 30 | 11182.28 | 3223.13 | 3.47× |
| [617e35c](results/all-617e35c-60.csv) | 162 | 300 | 138 | 0 | 30 | 11320.65 | 3223.99 | 3.51× |
| [dbaacf9](results/all-dbaacf9-60.csv) | 159 | 300 | 141 | 0 | 30 | 11365.25 | 3225.83 | 3.52× |
| [c5ede1d](results/all-c5ede1d-60.csv) | 167 | 305 | 138 | 0 | 25 | 11047.70 | 2801.01 | 3.94× |
| [3b60a77](results/all-3b60a77-60.csv) | 163 | 303 | 140 | 0 | 27 | 11158.65 | 3030.08 | 3.68× |
| [68585e1](results/all-68585e1-60.csv) | 165 | 306 | 141 | 0 | 24 | 11034.35 | 2777.58 | 3.97× |
| [467af30](results/all-467af30-60.csv) | 164 | 306 | 142 | 0 | 24 | 11071.94 | 2705.15 | 4.09× |
| [45f75bd](results/all-45f75bd-60.csv) | 168 | 307 | 139 | 0 | 23 | 11004.01 | 2692.29 | 4.09× |
| [3e53910](results/all-3e53910-60.csv) | 156 | 300 | 144 | 0 | 30 | 11708.65 | 3555.16 | 3.29× |
| [3e53910-repeat](results/all-3e53910-repeat-60.csv) | 166 | 308 | 142 | 0 | 22 | 11160.47 | 2839.01 | 3.93× |
| [fd44e2e](results/all-fd44e2e-60.csv) | 162 | 305 | 143 | 0 | 25 | 11222.14 | 3073.74 | 3.65× |
| [423b95a](results/all-423b95a-60.csv) | 163 | 308 | 145 | 0 | 22 | 11140.26 | 2735.17 | 4.07× |
| [6804646](results/all-6804646-60.csv) | 164 | 310 | 146 | 0 | 20 | 11083.46 | 2566.75 | 4.32× |
| [35b5f29](results/all-35b5f29-60.csv) | 163 | 309 | 146 | 0 | 21 | 11136.06 | 2641.47 | 4.22× |
| [7d1d1b2](results/all-7d1d1b2-60.csv) | 163 | 312 | 149 | 0 | 18 | 11203.88 | 2784.20 | 4.02× |
| [e70d5a0](results/all-e70d5a0-60.csv) | 163 | 311 | 148 | 0 | 19 | 11274.56 | 2738.53 | 4.12× |
| [b6da0c7](results/all-b6da0c7-60.csv) | 162 | 311 | 149 | 0 | 19 | 11253.78 | 2715.29 | 4.14× |
| [1b60714](results/all-1b60714-60.csv) | 165 | 313 | 148 | 0 | 17 | 11083.53 | 2446.05 | 4.53× |
| [ce6f697](results/all-ce6f697-60.csv) | 166 | 314 | 148 | 0 | 16 | 11083.18 | 2402.39 | 4.61× |
| [3f8dbca](results/all-3f8dbca-60.csv) | 167 | 314 | 147 | 0 | 16 | 11045.77 | 2252.85 | 4.90× |
| [d4cf728](results/all-d4cf728-60.csv) | 165 | 313 | 148 | 0 | 17 | 11122.00 | 2477.64 | 4.49× |
| [e11c703](results/all-e11c703-60.csv) | 164 | 314 | 150 | 0 | 16 | 11132.37 | 2367.69 | 4.70× |
| [f0c35b0](results/all-f0c35b0-60.csv) | 167 | 314 | 147 | 0 | 16 | 11053.48 | 2345.72 | 4.71× |
| [a58ba1d](results/all-a58ba1d-60.csv) | 162 | 308 | 146 | 0 | 22 | 11473.00 | 3054.63 | 3.76× |
| [37f2691](results/all-37f2691-60.csv) | 163 | 314 | 151 | 0 | 16 | 11196.44 | 2405.20 | 4.66× |
| [59f9851](results/all-59f9851-60.csv) | 164 | 314 | 150 | 0 | 16 | 11094.27 | 2295.19 | 4.83× |
| [f5e87fa](results/all-f5e87fa-60.csv) | 163 | 314 | 151 | 0 | 16 | 11101.52 | 2274.08 | 4.88× |
| [34a00a5](results/all-34a00a5-60.csv) | 167 | 313 | 146 | 0 | 17 | 11171.90 | 2417.40 | 4.62× |
| [e8327cc](results/all-e8327cc-60.csv) | 167 | 314 | 147 | 0 | 16 | 11100.65 | 2310.16 | 4.81× |
| [Frame mapping and clock cache](results/all-frame-cache-60.csv) | 170 | 315 | 145 | 0 | 15 | 10831.90 | 1857.14 | 5.83× |
| [Concrete initialization and symbolic suffix](results/all-burst-60.csv) | 173 | 316 | 143 | 0 | 14 | 10752.64 | 1711.02 | 6.28× |
| [Data changes and direct input reconstruction](results/all-direct-60.csv) | 173 | 316 | 143 | 0 | 14 | 10728.00 | 1645.35 | 6.52× |
| [Ordered transaction slots](results/all-slots-60.csv) | 173 | 317 | 144 | 0 | 13 | 10759.14 | 1630.47 | 6.60× |
| [Ternary coverage and arithmetic depth](results/all-depth-60.csv) | 173 | 317 | 144 | 0 | 13 | 10749.85 | 1594.15 | 6.74× |
| [In-place closure with mimalloc](results/all-inplace-mi-60.csv) | 172 | 317 | 145 | 0 | 13 | 10742.22 | 1451.35 | 7.40× |
| [Shared backward search and profile-guided CaDiCaL](results/all-sat-pgo-60.csv) | 172 | 318 | 146 | 0 | 12 | 10765.43 | 1496.18 | 7.20× |
| [Retained initial values](results/all-retained-60.csv) | 173 | 320 | 147 | 0 | 10 | 10746.95 | 1359.01 | 7.91× |
| [SAT decisions and variable compaction](results/all-decision-loop-60.csv) | 173 | 320 | 147 | 0 | 10 | 10746.18 | 1323.59 | 8.12× |
| [Input substitution in backward search](results/all-substitute-60.csv) | 173 | 320 | 147 | 0 | 10 | 10740.90 | 1316.67 | 8.16× |
| [Restoring only writable regions](results/all-sparse-60.csv) | 173 | 321 | 148 | 0 | 9 | 10727.24 | 1327.29 | 8.08× |
| [Paired trace search](results/all-paired-cone-60.csv) | 173 | 321 | 148 | 0 | 9 | 10733.26 | 1307.22 | 8.21× |
| [Packed local watches](results/all-packed-watch-60.csv) | 172 | 322 | 150 | 0 | 8 | 10743.62 | 1290.91 | 8.32× |
| [Three-valued simulation](results/all-ternary-batch-60.csv) | 173 | 322 | 149 | 0 | 8 | 10721.62 | 1229.81 | 8.72× |
| [Limiting failed literal deletions](results/all-paired-mic-60.csv) | 173 | 322 | 149 | 0 | 8 | 10753.30 | 1268.68 | 8.48× |
| [Keeping repeated SAT cores](results/all-clock-repeat-60.csv) | 173 | 322 | 149 | 0 | 8 | 10741.19 | 1218.59 | 8.81× |
| [Replaying traces before IC3 initialization](results/all-early-trace-60.csv) | 172 | 322 | 150 | 0 | 8 | 10745.84 | 1173.00 | 9.16× |
| [Profile-guided CaDiCaL with component splitting](results/all-profiled-parts-60.csv) | 173 | 322 | 149 | 0 | 8 | 10713.25 | 1150.52 | 9.31× |
| [Sharing arithmetic gates across branches](results/all-partition-pool-60.csv) | 170 | 322 | 152 | 0 | 8 | 10796.47 | 1278.43 | 8.45× |
| [Short clock prefixes](results/all-clock-prefix-60.csv) | 173 | 322 | 149 | 0 | 8 | 10756.28 | 1162.74 | 9.25× |
| [Guarded XOR comparisons](results/all-guarded-xor-60.csv) | 173 | 322 | 149 | 0 | 8 | 10726.69 | 1147.08 | 9.35× |

## Guarded XOR comparisons

The [new build](results/guarded-xor-builds.csv) includes incremental
simulation, delayed write search and a single XOR assumption for each
comparison bit. It used the same 24 jobs on CPUs 0–39 and 60 s wall limit
as the short prefix run. It solved the same 322 models. The 173 common
solves took 75.147 s on the candidate and its 149 additional solves took
591.934 s. Eight shared timeouts added 480 s. At 9.3513× the remaining
gap to 10× was 74.412 s.

The candidate took 15.659 s less than the short prefix run. Flute models
accounted for 13.419 s of savings and xepic_a17-p0 for 11.286 s. Other
models offset part of that gain. [Controlled pairs](results/guarded-xor-cli.csv)
on xepic_a17-p0 show a much smaller difference of 1.133 s. The
[three repeats](results/recheck-all-guarded-xor-60.csv) covered all
12 models slower than the original baseline. Ten remained slower by
median wall time. The largest median loss was 0.007 s.

In the [certificate regression](results/guarded-xor-regression.csv)
all 323 available hashes matched the delayed write regression, including
the independently checked witness for Veer p7. The regression allowed
120 s for these 323 models and 60 s for the other seven. It used ten jobs
for the first ten models and twelve thereafter. Veer p7 took 57.192 s
in that replay and timed out in the timed run. Only the 322 timed solves
appear in the [certificate manifest](results/certificates-guarded-xor.csv).
The manifest reuses the verification records for identical files.

## Short clock prefixes

The [pulse64 build](results/clock-prefix-builds.csv) reached **9.2508×**,
87.112 s short of 10×. On CPUs 0–39 with 24 jobs, the 173 common
answers took 75.998 s on the candidate, 149 additional answers took
606.742 s and eight timeouts cost 480 s. The [certificate run](results/clock-prefix-regression.csv)
matched all verdicts. Of [322 certificates](results/certificates-clock-prefix.csv),
320 matched verified hashes. Both changed traces passed independent
`aigsim -c` replay on the original circuits.

The candidate used 115.693 s less than the previous run. The entire
cv32e40x family accounted for only 2.216 s of that difference.
In [four simultaneous pairs per solved cv32e40x model](results/clock-prefix-crossover.csv)
with core swaps, p567 and p767 saved 6.556 s combined and the other
24 models cost 1.058 s more. This comparison excludes the four
shared timeouts. The original full timings stand.

Of the 12 models slower than the fixed baseline, 11 remained slower
in [three alternating repeats](results/recheck-all-clock-prefix-60.csv).
The largest median increase was 7 ms. These short repeats ran on
CPUs 24–31 during compilation of the next experiment.

## Sharing arithmetic gates across branches

The new build reached **8.4451×** with a 198.786 s gap to 10×. The 170
common solves took 76.788 s and the 152 additional solves took 721.645 s.
Eight shared timeouts cost 480 s per side. The candidate solved the same
322 models as the previous build. The 106 hard models took 1,070.081 s.

The build adds [a second substitution pass](results/partition-alias-cli.csv)
and [solver reuse](results/partition-pool-cli.csv). Problem13_label56 and
label59 together took 6.463 s less than in the previous full run. The
candidate total rose by 127.910 s. The 37 models that slowed down by at
least 20% and 0.5 s accounted for 125.374 s of that increase.

On those 37 models we ran [two pairs per model](results/partition-pool-slow.csv)
with both candidates starting together, swapping physical cores for the
second pair. The sums of per-model medians were 118.482 s for the previous
build and 115.931 s for the current build. Of the 20 that remained slower,
the largest increase was 0.056 s. The cause of the first-run difference
remains uncertain. Against the fixed baseline, 12 of 14 initially slower
models remained slower in [three alternating pairs](results/recheck-all-partition-pool-60.csv).
The median times across all 14 summed to 0.765 s and 0.928 s respectively.
All repeats are diagnostic and leave the full-suite result unchanged.

We also ran [both builds on all 322 shared candidate solves](results/partition-pool-crossover.csv)
to avoid selecting only models that initially slowed down. Twelve pairs
ran at a time on CPUs 0–23. Each pair started together on two cores of
the same socket and swapped cores for the second trial. With the 90 s
deadline charged for one timeout on Problem13_label56 in the previous
build, sums of the per-model means were 977.949 s and 956.778 s. For the
321 models that finished all four runs they were 904.044 s and 900.023 s,
a difference of 0.44%. On the second trial alone the two builds differed
by only 0.305 s across 322 models.

The [pool62 build](results/partition-pool-builds.csv) used the same profile,
compiler and allocator settings as the preceding run, with 24 jobs on
CPUs 0–39. The [separate certificate run](results/partition-pool-regression.csv)
matched all 330 outcomes. All [208 proofs and 114 traces](results/certificates-partition-pool.csv)
matched previously checked digests.

## Profile-guided CaDiCaL with component splitting

The candidate reached **9.3116×** with a 79.198 s gap to 10×. It spent
75.766 s on the 173 common solves and 594.757 s on the 149 additional
solves. Eight shared timeouts cost 480 s per side. If all existing solves
stay fixed, two additional solves would need to average at most 20.40 s
or three at most 33.60 s. The [106 hard models](results/hard-models.txt)
accounted for 963.181 s, including the eight timeouts.

The candidate took 22.481 s less than the previous full run. The 26
models used to compare builds accounted for 15.246 s of that difference.
Both component splitting and compiler settings changed, and host load
varies. For isolated comparisons, see the [component trials](results/partition-components-cli.csv)
and [profile trials](results/profiled-parts-cross.csv). The first profile
batch timed out on both Problem13 models in all three builds. All six
timeouts remain in the file. Both models finished in every trial of a
separate batch with fewer concurrent jobs.

No model slowed down by both 20% and 0.5 s relative to the previous
candidate. Against the fixed baseline, all 12 initially slower models
remained slower on the median of [three alternating trials](results/recheck-all-profiled-parts-60.csv).
Their medians summed to 0.491 s on the baseline and 0.529 s on the candidate.
Only the original 330 pairs count toward the speedup.

The run used 24 jobs on CPUs 0–39, Rust 1.99.1, Clang 21.1.8, LTO and
incremental compilation disabled, and static mimalloc 3.3.2. The
[sat build](results/profiled-parts-builds.csv) reused the CaDiCaL counts
from the [earlier profile experiment](results/pgo-builds.csv).
Its SHA-256 was
`b8fe86a59d4c8dedbd9d4e1dcaf6d9bf2c168333476627b5a88f35ac6900d272`.
The [separate certificate run](results/profiled-parts-regression.csv)
matched all 330 outcomes. The [208 proofs and 114 traces](results/certificates-profiled-parts.csv)
all matched previously checked digests.

## Replaying traces before IC3 initialization

The candidate retained all 322 answers and reached **9.1610×**. The 172
common solves took 76.171 s and the 150 additional solves took 616.833 s.
Eight shared timeouts cost 480 s per side. The gap to 10× is **98.420 s**.
With existing solves unchanged, two additional solves would need to average
at most 10.789 s, or three at most 27.193 s.

The 42 models newly solved before preprocessing took 6.653 s in total,
down from 27.069 s in the previous full run. They account for 20.417 s
of the 45.586 s difference. Timing on other models also varied between
runs. The [four paired trials](results/early-trace-cross.csv) isolate
the change on all 48 models matching the structural filter, including
the two misses and the four models handled by earlier searches.
The [106 hard models](results/hard-models.txt) accounted for 982.872 s
with 98 solved, the same 98 as before.

Only pc_sfifo_3.cil+token_ring.10.cil-1 slowed by at least 20% and 0.5 s
against the previous candidate. Its mean improved from 0.416 to 0.403 s
in [two repeats swapping cores](results/recheck-early-trace-vs-clock-repeat.csv).
Against the fixed baseline, 12 of 13 initially slower models remained
slower on the median of [three alternating trials](results/recheck-all-early-trace-60.csv).
Their medians summed to 0.502 s on the baseline and 0.536 s on the candidate.
Only the original full run counts toward the speedup.

The run used the previous build settings and 24 jobs on CPUs 0–39.
The candidate SHA-256 was
`0afec8518781965c527a6a5e638a2a5c3e3f89a588f91d80170ebec6718b82b6`.
The [separate certificate run](results/early-trace-regression.csv)
matched all 330 outcomes. Every digest in the [manifest](results/certificates-early-trace.csv)
matched a previously checked certificate, covering 208 proofs and 114 traces.

## Keeping repeated SAT cores

The candidate retained all 322 answers and reached **8.8144×**. It took
81.92 s on the 173 common solves and 656.67 s on 149 extra solves. The
eight shared timeouts cost another 480 s. The gap to 10× is **144.471 s**.
If the existing solves stay fixed, solving three timeouts in 11.84 s each
or four in 23.88 s each would close the gap.

The [106 hard models](results/hard-models.txt) accounted for 1,020.69 s
of the candidate time, including all eight timeouts. Compared with the
[previous fastest run](results/all-ternary-batch-60.csv), this group saved
only 1.13 s. The other 224 models saved 10.09 s. All three recent runs
solved the same 98 hard models.

The candidate took 50.09 s less than in the previous full run. The three
models with changed certificates accounted for 12.35 s of that difference.
The build also changed propagation snapshots and guarded comparisons.
Load varies between runs, so the full comparison cannot isolate any one
change. See the [same-core comparison](results/clock-repeat-narrow-cli.csv)
for the effect of retaining repeated cores on the tuning set.

Only ILA_Rocket_AND_problem took at least 20% and 0.5 s longer than in
the previous run. In [two repeats swapping cores](results/recheck-clock-repeat-vs-paired-mic.csv)
its mean fell from 2.403 to 2.339 s. Against the fixed baseline all 11
slower models remained slower on the median of [three alternating trials](results/recheck-all-clock-repeat-60.csv).
Their medians summed to 0.482 s on the baseline and 0.516 s on the candidate.
Only the original paired measurements count toward the speedup.

The run used 24 jobs on CPUs 0–39 and the same baseline and build settings
as the previous run. The candidate SHA-256 was
`298baeaa3722e5654060867228de15119458e31f21eb293e3fcb8ecdbecb8776`.
The [separate certificate run](results/clock-repeat-regression.csv)
matched all 330 outcomes. Of the [208 proofs and 114 traces](results/certificates-clock-repeat.csv),
319 matched previously checked digests. Both new proofs, cv32e40x-p144
and p568, passed [nine checks each](results/clock-repeat-checks.csv).
The veer_axi-p62 trace passed [40-frame replay](results/pipeline-refine-checks.csv).

## Limiting failed literal deletions

The candidate retained all 322 answers. Speedup fell to **8.4760×**,
leaving **193.349 s** to reach 10×. The 173 common solves took 1,333.30 s
on the baseline and 84.98 s on the candidate. The 149 extra solves took
703.70 s. Eight shared timeouts cost 480 s per side.

The inner IC3 solver for paired steps with internal signals tracks how
often it can drop a literal from a lemma. After at least 32 attempts, a
success rate below 20% limits the current pass to four consecutive failures.
In a [direct comparison](results/clock-mic-cross.csv) against the build
immediately before this change, the three affected models took 41.256 s
versus 37.029 s, summing medians. The settings were tuned on these models.

Since the previous full run the candidate also changed address comparisons,
gate storage and the order of projection and SAT calls. In the full runs
the three models above saved 3.69 s and the two address models saved 11.17 s.
The other 325 models took 53.73 s longer, leaving a net increase of 38.86 s.
The first part of the run overlapped separate proof checks and a test build
on other CPUs. Load and code differences both limit attribution.

Nine models took at least 20% and 0.5 s longer than in the previous run.
In [two rounds swapping cores](results/recheck-paired-mic-vs-ternary-batch.csv)
on CPUs 0–13, five still took longer on average and none met both thresholds.
The sum of means rose from 58.925 s to 59.016 s. For example, xepic_a17-p0
went from 26.943 s to 36.605 s in the full runs and from 20.553 s to 20.704 s
in the repeats. Against the fixed baseline, 11 of 12 slowdowns persisted
on the median of [three repeats](results/recheck-all-paired-mic-60.csv)
on CPUs 24–31, adding 0.054 s. The two repeat sets ran concurrently.
Only the original paired timings contribute to the totals.

The run used 24 jobs on CPUs 0–39 and the same fixed baseline as below.
Rust 1.99.1 built the candidate in release mode with static mimalloc 3.3.2,
LTO and incremental compilation disabled. Its SHA-256 was
`c7b72a7dc470558dbe652e8d41efbb6c32850765b7d2d63e746a2e9c9cf93ea3`.

The [certificate run](results/clock-mic-regression.csv) regenerated
[208 proofs and 114 traces](results/certificates-paired-mic.csv).
We reused validation for 320 identical digests. Of the [18 obligations](results/clock-mic-checks.csv)
for the two changed proofs, Kissat proved all nine for cv32e40x-p144 and
eight for veer_axi-p71. The full checker for the latter reached its 420 s
limit. ABC independently proved its remaining transition obligation in
364.88 s.

## Three-valued simulation of queued states

The candidate retained all 322 previous answers. The 173 common solves
took 1,301.62 s on the baseline and 82.01 s on the candidate. The other
149 solves took 667.80 s. Eight shared timeouts cost 480 s per side.
Overall speedup reached **8.7181×**, with **157.648 s** left to reach
10×. The 106 hard models accounted for 1,021.82 s of candidate time
and improved by 6.21× over the baseline.

[Three-valued simulation](../src/ic3/guided/batch.rs) evaluates up to
64 queued states before picking inputs. For example, a low register
already forces an AND gate low even if the other input is unknown.
This build also groups backward targets by data word and skips intervals
excluded by known high bits. Time on seven backward closure proofs fell
from 132.89 s to 108.37 s, including 23.31 s saved across the two
Problem13 models. The other 323 models saved 36.59 s in aggregate.
Timing on unrelated paths also varied, so the full 61.10 s difference
cannot be attributed to these search changes alone.

In a [direct comparison](results/partition-ternary-vs-packed-watch.csv)
with the previous timed binary, the seven proofs took 128.910 s versus
114.467 s, summing per-model medians. The candidate was faster in 13 of
14 same-core pairs. Two single-threaded jobs per model started together
on odd CPUs 1–27, swapping binaries for the second round. Each had 60 s
and omitted certificate output. The last trace replay overlapped this test.

The baseline solved Problem05_label42+token_ring.04.cil-2 in 47.09 s
after timing out in the preceding run. It took 45.22 and 41.74 s in
[two repeats](results/recheck-ternary-batch-baseline.csv).
Of 12 slowdowns against the baseline, 11 persisted on the median of
[three repeats](results/recheck-all-ternary-batch-60.csv), adding
0.117 s in total. Two models took at least 20% and 0.5 s longer than
in the preceding run. Both still had higher mean times after
[swapping cores](results/recheck-ternary-batch-vs-packed-watch.csv),
adding 0.218 s together. These repeats overlapped certificate generation.
Only the initial paired timings contribute to the totals.

The run used 24 jobs on CPUs 0–39. The fixed baseline had SHA-256
`a46f6ce5011e7a015d19b3a5676139ac40238f0d5c40272c014ea7663a3578d2`.
The candidate used Rust 1.99.1, release mode without LTO or incremental
compilation, and static mimalloc 3.3.2. Its SHA-256 was
`c1ecd0614aa77214d9615bf6abe81954ce9bd6635a2d0db7457d07cd2e7b1d24`.

After timing we regenerated [all 322 certificates](results/certificates-ternary-batch.csv).
Certifaiger replayed all 114 traces on the original circuits. We reused
validation for 206 proofs with identical digests. The two Problem13
proofs matched the [grouped target experiments](results/partition-row-merge-verify.csv).
For each we reran [both directions of the equivalence check](compare_invariants.py)
against the previous proof. The interfaces and latch equations matched,
and Kissat ruled out both differences. This transfers validation from the
[checked reference proofs](results/partition-shared-check.csv).
All 322 [route classifications](results/routes-ternary-batch.csv) stayed the same.

## Packing the local watch state

The candidate retained all 321 previous solves and finished Problem13_label59
in 53.97 s. The aggregate speedup was **8.3225×**. The 172 common solves
took 1,263.62 s and 84.15 s. The 150 additional solves took 726.76 s,
and eight shared timeouts cost 480 s on each side. The 106 hard models
improved by 5.89× over the baseline. The gap to 10× fell to 216.551 s.

GipSAT can now skip a satisfied or out-of-domain watch using one comparison.
In the [26-model crossover](results/gipsat-watch.csv), packing the assignment
and membership flag cut total time by 3.04%. This release also includes
[parallel evaluation of restricted words](algorithm.zh-CN.md#固定大部分输入后直接计算剩下的所有情况)
and propagation across their truth tables. The full run measures all changes
together. Across the same 15 paired proofs, time fell from 129.01 s to
114.16 s. The two Problem13 models saved 13.23 s including the previous
timeout. The remaining 313 models took 11.77 s longer in total.

The baseline timed out on Problem05_label42+token_ring.04.cil-2 after
solving it in 54.32 s in the preceding run. It finished in 34.92 s and
35.09 s in [two repeats](results/recheck-packed-watch-baseline.csv).
The candidate took 0.40 s in the full run. The original times remain
in the totals. Of 13 slowdowns against the baseline, 11 persisted on
the median of [three repeats](results/recheck-all-packed-watch-60.csv),
adding 0.095 s in total. Five solves took at least 20% and 0.5 s longer
than in the previous run. After [swapping cores](results/recheck-packed-watch-vs-paired-cone.csv),
two still had a higher mean, adding 0.122 s together.

The run used 24 jobs on CPUs 0–39. The timed binary had SHA-256
`5031456f336cd228f7f44dbd9caffa659bb8ec7bc4df1f38929671381d7b3e28`.
After timing, we regenerated [208 proofs and 114 traces](results/certificates-packed-watch.csv).
The 321 shared digests and [route records](results/routes-packed-watch.csv)
matched the preceding run. The new proof matched the independently
[checked Problem13_label59 proof](results/partition-shared-check.csv)
with SHA-256 `e37dcdc67606303f6d8b56336cbe92aab87bcdda71b48a2d2d85a3504d530849`.
We reused prior validation for matching digests. The repeats overlapped
certificate generation.

## Searching for a wide trace in the paired model

The candidate solved **321 of 330**, matching the preceding run exactly.
The aggregate speedup was **8.2107×** and the median per-model speedup
was 12.14×. The 173 common solves took 1,313.26 s and 86.00 s. The 148
additional solves took 681.22 s. Nine shared timeouts cost 540 s on each
side. The gap to 10× was 233.897 s. The 106 hard models improved by 5.82×
over the baseline.

On wide systems with a clock, a pending depth-25 probe could keep IC3
waiting for level 16. The paired engine now searches the relevant logic
at pair 12 after it has established the initial assignments. A failed
probe leaves the engine ready for IC3. A successful probe still needs
single-step replay on the original circuit.

In [six rounds swapping CPUs 24 and 25](results/clock-cone-recheck.csv),
the median time for cv32e40x-p767 fell from 7.26 s to 4.67 s including
trace output. All 12 traces passed independent simulation. The trial
build logged all paired traces as IC3 obligations. The full run used
the same algorithm with a distinct log message for the paired probe.
It used 24 jobs on CPUs 0–39. The candidate total fell by 20.07 s and
baseline time rose by 6.01 s. The 2.91 s saving on p767 accounts for
only part of that change. The other four hard cv32e40x models still
timed out.

Of 12 slowdowns against the baseline, ten remained slower on the median
of [three alternating repeats](results/recheck-all-paired-cone-60.csv)
on CPU 37. The positive differences totaled 0.037 s. Two models took
at least 20% and 0.5 s longer than in the preceding run. Both were
slightly faster on the mean of [two CPU-swapped repeats](results/recheck-paired-cone-vs-sparse.csv).
Those repeats overlapped certificate generation.

The timed build had SHA-256
`5719e9750135394ab8e33b0654ec15a70fd4b9c0b729484abb2e8dad03828b1d`.
The release test build overlapped the first 32 s of the run.
After timing we regenerated 207 proofs and 114 counterexamples.
Both the [certificate digests](results/certificates-paired-cone.csv)
and the [routes](results/routes-paired-cone.csv) matched the preceding
run on 320 models. We reused prior independent validation for those
matching files. Certifaiger simulated the changed p767 trace on the
original circuit and accepted it.

## Restoring only writable regions

The candidate solved **321 of 330** and kept all 320 previous answers.
Aggregate speedup was **8.0821×**, with a median per-model speedup of
12.30×. The 173 common solves took 1,307.24 s and 88.19 s. The candidate
spent 699.10 s on the 148 additional solves. Nine shared timeouts cost
540 s on each side. The remaining gap to 10× was 254.567 s.

Each backward target can have hundreds of control branches. Only the
variables in the propagation table can change between branches. We mark
their 64-byte blocks after rebasing the second frame and restore adjacent
blocks together. Each branch still gets fresh SAT variable numbers.
The [four-round prototype crossover](results/partition-sparse-crossover.csv)
separates partial restoration (`c`) from reusing the allocation for the
variable map (`m`). The combination (`cm`) was faster in all eight pairs.

The [CLI comparison](results/partition-sparse-cli.csv) names the previous
build `final` and this candidate `sparse`. With both proof output and a
60 s limit, the previous build finished two out of four Problem13 trials
and the candidate timed out in all four. In a separate 105 s comparison
on the same socket for each pair, both builds finished all four trials.
The candidate was faster in every pair, with the sum falling from
236.90 s to 226.65 s. Other experiments overlapped these local runs.

The full run used 24 pairs on CPUs 0–39 after the local trials finished.
Problem13_label56 finished in 56.05 s, saving 3.95 s against its previous
timeout. The other 320 answers took 14.58 s longer in aggregate.
The candidate total rose by 10.63 s while the baseline fell by 13.66 s.
The full run provides evidence for an additional solve, with no aggregate
speedup over the preceding run.

Of 13 slowdowns against the original baseline, 11 remained slower on
the median of [three alternating repeats](results/recheck-all-sparse-60.csv)
on CPU 37. The positive differences totaled 0.045 s. We also ran
[two rounds with CPU assignments swapped](results/recheck-sparse-vs-substitute.csv)
against the preceding candidate during certificate generation.
On Problem13_label56 the preceding candidate took 57.54 s and 46.43 s.
The new build timed out once and then took 43.53 s. The five other models
had slowed by at least 20% and 0.5 s each in the full run. None met both
thresholds on the repeat means.

We regenerated 207 proofs and 114 counterexamples after timing. The 320
common answers had identical [certificate digests](results/certificates-sparse.csv)
and [route records](results/routes-sparse.csv) to the preceding run.
The proof for Problem13_label56 matched the digest previously checked
against [nine obligations](results/partition-shared-check.csv). We reused
independent validation for matching models, results and SHA-256 digests.
The 106 hard models improved by 5.76× over the original baseline.

## Input substitution in backward search

The candidate solved **320 of 330** with an aggregate speedup of **8.1577×**
and a median per-model speedup of 12.34×. The 173 common solves took
1,320.90 s and 87.17 s. The 147 additional solves took 629.49 s against
8,820 s in timeouts. Ten shared timeouts cost 600 s on each side.
Reaching 10× requires another 242.575 s. If existing solve times stay
fixed, five additional solves would have to average at most 11.485 s.

The new search uses equalities between input literals and expressions
to reduce the formula for one branch. An unsatisfiable reduced formula
rules out the branch. When selecting bits to cover sampled states, the
solver returns to the original formula. The [prototype measurements](results/partition-residual-filter.csv)
compare this approach with expanding arithmetic earlier and sharing a
local SAT solver across branches.

We kept the previous build settings and used 24 pairs on CPUs 0–39.
The [first two rounds](results/partition-residual-final.csv) and
[two follow-up rounds](results/partition-residual-confirm.csv) identify
the full-suite binary as `final` and the previous candidate as `combined`.
At lower concurrency the two Problem13 models took 415.08 s and 398.98 s
across eight pairs including proof output. Both still timed out in the
full suite. The solved set was unchanged. Candidate time fell by 6.92 s
and baseline time fell by 5.28 s between runs. The full-suite difference
is too small to attribute to substitution alone.

Of 13 slowdowns against the baseline, ten remained slower on the median
of [three alternating repeats](results/recheck-all-substitute-60.csv)
on CPU 37, with a total positive excess of 0.034 s. Against the previous
candidate, Problem19_label01, Ridecore_BNE_sanity and fastfir_second-p10
slowed by at least 20% and 0.5 s each. In [two CPU-swapped repeats](results/recheck-substitute-vs-decision-loop.csv)
all three means were still higher, by 0.251 s in total. None still met
both thresholds. These repeats overlapped certificate generation.

The candidate regenerated 206 proofs and 114 counterexamples after timing.
All [certificate digests](results/certificates-substitute.csv) and
[route records](results/routes-substitute.csv) matched the previous
run exactly. We reused the independent validation associated with each
digest. The 106 hard models improved by 5.80× over the original baseline.

## SAT decisions and variable compaction

The candidate solved **320 of 330** for an aggregate **8.1190×** speedup.
The 173 common solves took 1,326.18 s and 88.22 s. The 147 additional solves
took 635.37 s against 8,820 s in timeouts. The median per-model speedup was
12.19×. The 106 hard models improved by 5.79×. The ten remaining timeouts
cost 600 s. With the other 320 times unchanged, saving the remaining
248.968 s requires, for example, five new solves averaging at most 10.206 s.

We kept the previous toolchains and build settings listed below. We ran
24 pairs on CPUs 0–39 with a 60 s deadline per process. A short diagnostic
build overlapped timing. The [combined binary](results/decision-loop-builds.csv)
regenerated 206 proofs and 114 counterexamples after timing. All
[certificate hashes](results/certificates-decision-loop.csv) matched the
previously checked files, so we reused their independent check results.
The [route records](results/routes-decision-loop.csv) also matched exactly.

The candidate saved 35.42 s over the previous run on the same 320 solves,
including 20.05 s on YosysHQ. In [four paired repeats](results/decision-loop-pairs.csv)
on 17 two-step models, changing the SAT loop alone reduced the sum of medians
from 153.32 s to 146.83 s. The combined build reduced it from 150.05 s to
145.90 s in a separate comparison. In the [preprocessing comparison](results/dense-preprocess.csv),
all 35 YosysHQ medians fell. These separate runs had different host loads.

Of the 15 slowdowns against the original baseline, 13 remained slower in
[three alternating repeats](results/recheck-all-decision-loop-60.csv) on
CPU 37, with 0.057 s total positive median excess. Against the previous
candidate, only Problem11_label08 slowed by at least 20% and 0.5 s.
Its 2.637 s to 3.283 s change shrank to 1.874 s to 1.908 s on average in
[two CPU-swapped pairs](results/recheck-decision-loop-vs-retained.csv).
We also retested veer_axi-p73 after mixed results in the two-step group.
Its median rose from 14.637 s to 15.507 s in [three alternating pairs](results/recheck-decision-loop-p73.csv)
on CPU 36. All repeats are separate from the official timing rows.

## Retained initial values

The candidate solved **320 of 330** with a capped speedup of **7.9079×**
and a per-model median of 11.52×. The 173 common solves took 1,326.95 s
and 91.90 s. The other 147 solves cut 8,820 s to 667.10 s. The ten shared
timeouts cost 600 s each side. Reaching 10× requires saving another
284.313 s. Even reducing all 173 common solves to zero would leave
192.41 s to save elsewhere.

We used the same Rust 1.95.0 baseline with LTO as in the previous run.
The workspace candidate used Rust 1.99.1, incremental release compilation,
LTO off, static mimalloc 3.3.2 and no profile-guided optimization.
The [binary digest](results/flute-retained.csv) also identifies the
executable used for certificate generation. We ran 24 pairs on CPUs 0–39.
Compilation, tests and a single-thread diagnostic overlapped part of the
run. Differences between builds and host load affect the aggregate ratio.

The [Flute ablation](results/flute-ablation.csv) separates two choices.
Allowing a dedicated input to identify a register that may retain its
initial value enabled all three new solves. Checking the first possible
error reduced symbolic expansion. With the previous initial values,
both query orders failed even with the higher input limit. These are
restricted window queries and cannot establish safety. The three new
solves took 18.423 s together, saving 161.577 s. Relative to the preceding
run, the 317 common solves took 23.231 s longer. Problem13_label56 went
from 58.823 s to a timeout. This leaves a net saving of 137.170 s.

We repeated [all 17 slowdowns](results/recheck-all-retained-60.csv)
against the baseline three times on CPU 37, alternating execution order.
Thirteen medians remained slower, with 0.061 s combined excess. All
repeats are separate from the full-suite measurements.

Compared with the previous candidate, 12 common solves slowed down by
at least 20% and 0.5 s. In [two additional pairs](results/recheck-retained-vs-sat-pgo.csv)
with CPU assignments swapped, the sums of means were 69.06 and 71.86 s.
Ten remained slower by mean time, none by both thresholds.
In [separate pairs](results/recheck-retained-problem13.csv), the previous
binary solved both Problem13 models twice. The new binary timed out on
both in the first pair, then solved label56 in 54.49 s and label59 in
52.83 s. These results show sensitivity to the deadline.

We regenerated [206 proofs and 114 counterexamples](results/certificates-retained.csv).
All 317 common solves matched the previous checked digests and
[replay routes](results/routes-retained.csv). Certifaiger checked all
three new traces on the original models. For a [numbering check](results/flute-shuffle.csv)
we stripped names with `aigtoaig -s` and shuffled the input and latch
definitions in ASCII order with a fresh Python `random.Random(17)` for
each circuit, inputs first. All three renumbered circuits still switched
after 513 steps and reached property 0 at depth 529. The traces passed
`check_sat` on the new circuits and again after undoing the permutations
on the original circuits. These checks reuse the same designs.

## Shared backward search and profile-guided CaDiCaL

The baseline was the same Rust 1.95.0 release binary of `036f363` with LTO
as in the in-place run. The candidate was the [sat build](results/pgo-builds.csv)
with Rust 1.99.1, LTO off, mimalloc 3.3.2 and Clang 21.1.8. Only the
126-model development sample supplied [training counts](profile_sample.py).
We ran 24 independent pairs on CPUs 0–39, alternating the starting binary.
Each process ran single-threaded with a 60 s wall deadline. The changes in
toolchain, search and host load prevent attributing the overall difference
to profiling alone.

The 172 common solves took 1,285.43 vs 87.66 s. The 146 candidate-only
solves cost 8,760 vs 688.52 s. Twelve shared timeouts cost 720 s per side.
The aggregate ratio was **7.1953×**, with a per-model median of 11.95×.
The gap to 10× was 419.634 s. Problem13_label56 gained a solve in 58.823 s,
saving 1.177 s against the timeout penalty. The previous 317 solves cost
46.003 s more in aggregate. Problem13_label59 remained a timeout.

[Three alternating repeats](results/recheck-all-sat-pgo-60.csv) of the 15
slowdowns against the baseline left 14 slower medians with 0.102 s combined
excess. Compared with the in-place candidate, seven solves slowed by at
least 20% and 0.5 s. [Two more pairs per model](results/recheck-sat-pgo-vs-inplace.csv)
swapped the two CPUs in the second round. The in-place binary took 160.37 s
and the new one took 167.48 s. Four models remained slower by mean time.
None remained above both thresholds. These repeats leave the original
timings unchanged.

All [207 proofs and 111 counterexamples](results/certificates-sat-pgo.csv)
were regenerated outside the timed run. The 317 previous digests and
[replay routes](results/routes-sat-pgo.csv) matched. In the 12-worker replay,
Problem13_label56 reached the external 220 s limit. A [separate two-model
replay](results/pgo-replay.csv) with debug logging took 44.166 s for that
model and produced the exact proof from the [nine independent checks](results/partition-shared-check.csv).
We reused those checks by digest. Problem13_label59 also reproduced its
proof in 49.217 s, but its timed result remains a timeout.

## In-place closure with mimalloc

Rust 1.95.0 release builds with LTO ran 24 pairs on CPUs 0–39, alternating
the starting binary by model index. The baseline was the regular build of
`036f363`. The candidate used polarity-aware projection, disjunctive sample
covers, in-place construction of the backward invariant and a static link
to mimalloc 3.3.2. The normal Cargo build still uses the system allocator.
The [allocator comparison](results/allocator-paired.csv) and [in-place
comparison](results/partition-in-place.csv) use different builds and loads.
Their effects cannot be added to predict this run.

The 172 common solves cost 1,262.22 vs 81.73 s, and the 145 additional
solves cost 8,700 vs 589.62 s. Shared timeouts cost 780 s on each side.
The median ratio was 12.73×. The capped total improved by **7.4015×**.
The 10× target leaves a gap of 377.130 s. At unchanged cost on the 317
solves, this requires solving at least seven more models. With exactly
seven new solves their mean must be at most 6.124 s.

The [317 regenerated certificates](results/certificates-inplace-mi.csv)
matched the previous verified SHA-256 digests, including 206 proofs and
111 traces. All [replay routes](results/routes-inplace-mi.csv) matched.
The solved set stayed the same. The baseline timed out this time on
Problem05_label42+token_ring.04.cil-2, which the candidate solved in both runs.

[Three alternating repeats](results/recheck-all-inplace-mi-60.csv) of
all ten initial slowdowns against the baseline left eight slower medians
with a combined excess of 0.018 s. Only p129 slowed by both 20% and 0.5 s
against the previous candidate. Its [three repeats on CPU 37](results/recheck-inplace-mi-vs-depth.csv)
gave medians of 1.611 vs 1.408 s. The table retains all first timings.

## Ternary coverage and arithmetic depth

Rust 1.95.0 release builds with LTO ran 24 pairs at a time on CPUs 0–39.
Each pair alternated its starting binary by model index. The solved set
matched the ordered slot run. Compared with `036f363`, common solves cost
1,329.85 vs 95.74 s and the 144 additional solves cost 8,640 vs 718.41 s.
The 13 shared timeouts cost 780 s per build. The median ratio was 10.55×.
The aggregate ratio was 6.74×, leaving 519.165 s to save.

The [317 regenerated certificates](results/certificates-depth.csv) included
206 proofs and 111 counterexamples. 315 SHA-256 digests matched the previous
verified records. Certifaiger checked both changed proofs. The [replay
diagnostics](results/routes-depth.csv) changed for the same two models.
Ternary coverage replaced frame propagation on counter_bit_width_small
(11.483 to 0.071 s) and strengthening on gcd_2_3 (0.279 to 0.122 s).
These differences compare separate runs. The overall 36.32 s decrease
also includes host variation and changes to SAT, two-step construction,
guarded comparisons and [word expansion order](results/partition-depth-orders.csv).

All 11 initial slowdowns against `036f363` were [repeated three times](results/recheck-all-depth-60.csv)
on CPU 37 in alternating order. Four higher medians remained, totaling
0.023 s of excess. Against the ordered slot build, two increases reached
both 20% and 0.5 s. In [three alternating pairs](results/recheck-depth-vs-slots.csv)
on CPUs 34–35, p472 went from 4.265 to 4.100 s and mem_slave_tlm from
7.129 to 6.696 s by median. Those pairs overlapped certificate replay.
All first-run costs stand.

## Ordered transaction slots

The [recognizer](../src/ic3/induction/slots/recognize.rs) finds common
latch enables, separates the request and response counters, and recovers
the age matrix and the shared read position. It derives the total counter
one carry stage at a time. Each slot contributes up to two pending responses.
A single shared table grows from the initial projection through 32, 321,
891 and 913 entries. The solver checks the resulting predicate on the
original relation and emits a three-step induction proof.

Against the direct reconstruction run, xepic_a12 moved from a timeout to
a 9.54 s proof. All other answers were unchanged. The other 329 models
together took 35.58 s more across the two runs. These separate runs also
include host variation and changes to SAT domain traversal. The 14.88 s
total saving cannot be attributed to slot projection alone.
Of nine initial slowdowns against 036f363, [three alternating pairs](results/recheck-all-slots-60.csv)
per model left five higher medians with 0.024 s total excess.
First-run times are retained throughout.

The [replay log summary](results/routes-slots.csv) identifies one completion
through this method. The [certificate manifest](results/certificates-slots.csv)
contains 206 proofs and 111 counterexamples. The 316 earlier digests matched.
Certifaiger checked the new proof and [six additional variants](results/slots-variants.csv)
outside the timed run. Two independent renamings of the inputs and latches
still used the slot proof. Changing reset, the error update, the comparison
or the low counter bit gave replayable failures at depths 0, 1, 3 and 6.

## Changes after the initial comparison

* `c65dd83` simulates 64 paths per machine word, resampling inputs that violate
  constraints. It varies the duration of stable inputs and tries pulses.
  It also limits abstract counterexample refinement and defers sequential
  equivalence checking on large systems. The single lost solve was
  `Problem05_label42+token_ring.04.cil-2`, at 59.45 s on the baseline.
* `a1c186a` searches for short paths through mutually exclusive control
  states. It uses minimum-cost matching to prioritize candidate states
  and reconstructs concrete transitions with SAT. See the [level_5
  witness](witnesses/README.md).
* `799ad7d` also probes short unrollings on weakly initialized systems
  where most latch updates copy input bits. It can restrict some input
  words to small values. The candidate found `Problem05_label42` in
  14.25 s. Probes only report a counterexample after checking the full
  trace against the original transition system. Unsuccessful probes
  contribute no lemmas or depth claims.

* `3851c61` limits SAT restarts during generalization and propagation,
  schedules retries with different preprocessing and abstraction settings,
  and probes concrete inputs near 32-bit boundary values.
* `f5087bc` tries k-induction on the original transition relation after
  IC3 has established a safe prefix. It checks any additional base cases
  before accepting an inductive step. This solved the two butterfly ck3
  properties. New simulation patterns vary control signals independently
  and tag data by cycle. The long shift register failed at depth 256.
* `5c6c436` explores small reachable sets from fully specified initial
  states. It propagates known bits, then uses SAT to enumerate distinct
  assignments to the remaining successor bits. A safety proof requires
  exhausting all successors and excluding bad on every reachable state.
  The state and query limits return control to IC3. The release also
  adjusts retry budgets and attempts short induction on large logic cones.

## Breakdown for 5c6c436

| Published time | Models | Both solved | New only | Baseline only | Neither | Slower on common solves | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ≤1 s | 126 | 120 | 6 | 0 | 0 | 21 | 13.04× |
| >1 to 60 s | 98 | 41 | 44 | 1 | 12 | 4 | 2.97× |
| >60 s | 50 | 0 | 8 | 0 | 42 | 0 | 1.15× |
| Unsolved | 56 | 0 | 2 | 0 | 54 | 0 | 1.04× |

The median speedup was 1.25× across all 330 models. The 161 common solves
sped up 2.99× in aggregate, with 25 slowdowns. The candidate spent 6540 s
on 109 timeouts alone. The 10× target for this run is 1115.21 s.

Three fresh trials per configuration cover the [current flags](results/recheck-5c6c436-60.csv)
and [five previously flagged cases](results/former-5c6c436-60.csv).
The table reports medians in seconds. On p608 the baseline finished in all
three trials and the candidate in none. The adaptive policy retried twice
within 12 s in a separate diagnostic and did not finish within 150 s.
The p581 gap is smaller than before but remains sensitive to load.
One of its baseline trials timed out.

| Model | Baseline | Candidate | Adaptive off |
| --- | ---: | ---: | ---: |
| qflexpress p39 | 0.505 | 0.852 | 0.491 |
| a19-p13 | 3.146 | 3.428 | 3.103 |
| cv32e40x-p608 | 40.979 | 60 | 38.485 |
| ck1-p160 | 1.073 | 1.141 | 1.062 |
| ck2-p229 | 1.519 | 1.468 | 1.470 |
| rast-p0 | 25.869 | 25.806 | 24.018 |
| cv32e40x-p581 | 30.705 | 32.171 | 25.067 |
| sqrt1-ll_valuebound100 | 60 | 0.982 | 60 |

## Breakdown for f5087bc

| Published time | Models | Both solved | New only | Baseline only | Neither | Slower on common solves | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ≤1 s | 126 | 119 | 7 | 0 | 0 | 30 | 11.27× |
| >1 to 60 s | 98 | 40 | 43 | 0 | 15 | 5 | 2.70× |
| >60 s | 50 | 0 | 7 | 0 | 43 | 0 | 1.14× |
| Unsolved | 56 | 0 | 1 | 0 | 55 | 0 | 1.02× |

The 113 double timeouts cost 6780 s, or 89.7% of candidate time. The
159 common solves sped up 3.05× in aggregate. The median speedup across
all 330 was 1.18×. The 10× goal would require at most 1136.74 s in total.

### Regression checks

Each row below gives the median in seconds for three fresh trials. The
screen selects losses and slowdowns of at least 20% and 0.5 s. The
last column disables adaptive features in the candidate.

| [3851c61](results/recheck-3851c61-60.csv) | Baseline | Candidate | Adaptive off |
| --- | ---: | ---: | ---: |
| cal154 | 8.009 | 6.036 | 7.281 |
| ck1-p160 | 0.909 | 1.679 | 0.853 |
| rast-p0 | 32.625 | 35.040 | 27.624 |
| minepump product39 | 1.908 | 1.029 | 1.853 |
| cv32e40x-p581 | 49.003 | 60 | 52.735 |
| sqrt1-ll_valuebound100 | 60 | 60 | 60 |

| [f5087bc](results/recheck-f5087bc-60.csv) | Baseline | Candidate | Adaptive off |
| --- | ---: | ---: | ---: |
| cal122 | 5.808 | 6.038 | 6.310 |
| ck1-p160 | 0.813 | 1.350 | 0.792 |
| ck2-p229 | 1.114 | 1.384 | 1.102 |
| rast-p0 | 20.879 | 23.946 | 21.147 |

The p160 regression reproduced in both rounds. The p581 regression
reproduced on `3851c61`. Both versions timed out on it in the
`f5087bc` comparison. The only lost solve on `3851c61`, sqrt1, took
59.80 s on the baseline and timed out on both in the median recheck.
A double timeout cannot establish whether a regression has gone away.

## Breakdown for 799ad7d

Groups use the published `ric3` times. The 126-model tuning sample is the
first row. The 119 double timeouts alone cost 7140 s, 91.6% of total
candidate time. At this baseline the 10× target allows 1116.48 s for the
entire suite, including at most 18 timeouts even if all solves were free.
The speedup on the 163 common solves was 3.35×. The median ratio across all
330 was 1.09×. These measurements leave the 10× target open.

| Published time | Models | Both solved | New only | Baseline only | Neither | Slower on common solves | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ≤1 s | 126 | 121 | 5 | 0 | 0 | 23 | 13.60× |
| >1 to 60 s | 98 | 42 | 36 | 0 | 20 | 9 | 2.39× |
| >60 s | 50 | 0 | 6 | 0 | 44 | 0 | 1.10× |
| Unsolved | 56 | 0 | 1 | 0 | 55 | 0 | 1.02× |

[Three new trials](results/recheck-799ad7d-60.csv) rotated the baseline,
candidate and candidate with `--adaptive false` for every slowdown of at
least 20% and 0.5 s. Only `p39` met both thresholds again. The smaller
slowdowns on `p229` and `57_miter` also warrant attention. All times below
are medians in seconds, excluding the screening run.

| Model | Baseline | Candidate | Adaptive off |
| --- | ---: | ---: | ---: |
| bakery.3.prop1-func-interl | 2.212 | 2.167 | 2.154 |
| cal90 | 4.787 | 4.310 | 4.829 |
| dblclockfft_butterfly_ck2_r0-p229 | 1.062 | 1.489 | 1.031 |
| qspiflash_qflexpress_divfive-p39 | 0.482 | 1.178 | 0.499 |
| benchmarks_output_btor2_example_57_miter_miter | 3.861 | 4.478 | 3.838 |

## Reproduction

Use the [build instructions and data hashes](README.md), checking out the
corresponding candidate revision for the new binary. Certificate generation
and validation run separately from timing. The checker command uses
Certifaiger `b540f0c`. Retain the logs to distinguish time limits, generation
errors and checker failures.

```sh
python3 -B benchmarks/hwmcc25.py run "$data" "$base" "$new" --suite all \
  --jobs 32 --repeat 1 --timeout 60 --output comparison.csv
python3 -B benchmarks/hwmcc25.py report comparison.csv --data "$data"
python3 -B benchmarks/recheck.py "$data" "$base" "$new" comparison.csv \
  --jobs 5 --timeout 60 --output recheck.csv
python3 -B benchmarks/check_results.py "$data" "$new" "$certifaiger/bin/check" \
  comparison.csv verification --jobs 4
```

## Independent validation of 799ad7d

[All 211 definitive answers](results/certificates-799ad7d.csv) were
regenerated with the same release binary, outside timing. Their model names
and verdicts exactly match the timed results. All 81 counterexamples passed
simulation, including the previously unresolved `level_5`. For 127 of the
130 safety proofs, Certifaiger's default checker completed successfully.
For `cal78`, `494_miter` and `Problem10_label27`, the default Kissat process
was stopped during Transition after separate validation. These three runs
returned exit code 1 and are identified as `valid_abc_9` in the table.
We regenerated the obligations from each original circuit and its proof.
ABC returned UNSAT on all nine obligations for each of the three circuits.
To reproduce this second check in an empty directory, set absolute paths
for the original model, proof and Certifaiger checkout and use Yosys 0.67.

```sh
"$certifaiger/bin/certifaiger" "$model" "$proof" obligations.aig
"$certifaiger/bin/aigsplit" -n obligations.aig split_
for part in Base Closure Decrease Inductive Liveness Reset Safety Stable Transition
do
  yosys-abc -c "read_aiger $part.aig; fraig; sat" | grep '^UNSATISFIABLE' || exit 1
done
```

## Independent validation of 3851c61 and f5087bc

Each definitive result was regenerated with the corresponding release
binary. The manifests include SHA-256 hashes of the regenerated witnesses.
A previous successful check was reused only for a byte-identical witness
on the same model with the same verdict. Other witnesses went through
Certifaiger. As above, `valid_abc_9` identifies proofs whose nine
obligations were discharged by ABC, including the updated proof for
`494_miter` after the default check reached its deadline.

| Release | SAT | UNSAT | Reused checks | Total validated |
| --- | ---: | ---: | ---: | ---: |
| [3851c61](results/certificates-3851c61.csv) | 82 | 132 | 170 | 214 |
| [f5087bc](results/certificates-f5087bc.csv) | 83 | 134 | 216 | 217 |

## Independent validation of 5c6c436

The [manifest](results/certificates-5c6c436.csv) covers all 82 SAT and
139 UNSAT answers. Of these, 220 regenerated certificates were identical
to previously verified certificates on the same models. The remaining
proof, for `Problem10_label21`, passed all nine Certifaiger checks.
The Transition obligation alone took about 1,617 s outside the timed run.
We also confirmed the answer separately by translating
the original AIGER circuit directly into five SAT queries. Kissat found
no first violation at depths 0 through 3 and no violation at depth 4
from an arbitrary starting state with four safe frames. All queries
include the original constraints. The checker is independent of rIC3's
transition system, proof and unrolling code.

```sh
model="$data/bitlevel/safety/2025/sosylab/safety-func/eca-rers2012/Problem10_label21.aig"
"$certifaiger/bin/aigtoaig" "$model" original.aag
python3 -B benchmarks/check_induction.py original.aag "$certifaiger/bin/kissat" 4
```

## Relational inputs and retries

`1c892f6` looks for cycles in weakly initialized transition systems.
It samples one input word and lets SAT choose the remaining inputs.
The solver checks any proposed trace on the original circuit. This
found four depth-18 counterexamples in the Problem14 family. On large
register arrays the retry with internal signals now allows limited
counterexample generalization. This recovered `p608` and solved `p667`.

`a55135a` also samples paths that preserve a candidate validity bit and
reserves simulation lanes for single input pulses. These found concrete
traces for `prodbin-ll_unwindbound10` and `geo1-u_valuebound100`.
Regenerated certificates matched verified witnesses byte for byte on
222 of the [226 answers for 1c892f6](results/certificates-1c892f6.csv)
and all [228 answers for a55135a](results/certificates-a55135a.csv).
The four new witnesses passed Certifaiger.

| Published time | Models | Both solved | New only | Baseline only | Neither | Slower on common solves | Speedup for a55135a |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ≤1 s | 126 | 120 | 6 | 0 | 0 | 21 | 13.23× |
| >1 to 60 s | 98 | 45 | 42 | 1 | 10 | 6 | 3.22× |
| >60 s | 50 | 0 | 12 | 0 | 38 | 0 | 1.24× |
| Unsolved | 56 | 0 | 3 | 0 | 53 | 0 | 1.06× |

We reran each lost solve and each slowdown of at least 20% and 0.5 s
three times per configuration. Both [1c892f6](results/recheck-1c892f6-60.csv)
and [a55135a](results/recheck-a55135a-60.csv) lost only `p581`. Its
median rose from 33.14 to 59.78 s and from 24.62 to 43.50 s respectively.
Each candidate timed out once in the three repeats. Disabling adaptation
brought the medians back to 34.96 and 25.85 s. No other flagged model met
both slowdown thresholds on the medians. Smaller regressions remain,
including `qflexpress_divfive-p39` at 0.45 to 0.77 s on the latter run.

## Reset and data projection

`3578f6f` enumerates the small input support of the one-step preimage
of bad, then checks initiation and inductiveness of the strengthened
property. This solved `stack-p0` in 1.44 s in the `c7efa62` comparison.
That build also limits literal deletion attempts in a single frame
of an internal-signal retry. All 168 baseline solves were preserved.
The [three repeats](results/recheck-c7efa62-60.csv) still show a
slowdown for `p581` from 36.55 to 42.45 s, with all trials solving.
Medians for `p567` and `elevator_spec3_product19` improved slightly
and by 6.60 s respectively. The [certificate table](results/certificates-c7efa62.csv)
covers 88 SAT and 142 UNSAT answers. Of those, 229 matched earlier
verified witnesses on the same models.

`ceb2bf1` identifies reset candidates by propagating a single input bit
from an unknown state. It drops data bits based on a short lookahead,
then checks safety and closure of all resulting cubes, including every
valuation of the dropped bits. A factored disjunction of the cubes
serves as an invariant. This solved `gcd_2_3` in 0.28 s. The other
230 [certificates](results/certificates-ceb2bf1.csv) were byte-identical
to previously checked witnesses. On the 50 models where the published
rIC3 time exceeded 60 s, 13 were solved, a 1.27× aggregate speedup.
Four of the 56 without a published rIC3 solve were solved, at 1.08×.
On common solves 29 times increased. The only case meeting both
slowdown thresholds was `qflexpress_divfive-p65`. Its [repeat medians](results/recheck-ceb2bf1-60.csv)
were 2.23 s on the baseline, 2.78 s with adaptive search and 2.42 s
with adaptation disabled. This warrants further investigation.

The candidate's total rose by 23.39 s between these runs, while the
paired baseline rose by 81.18 s. The change in the rounded speedup
alone does not establish an improvement between the two candidates.

`bf3de48` groups states with identical data and mutually reachable control
settings. It searches these regions backwards and reconstructs a concrete
path, including control transitions. The new solve was `level_73` in 8.04 s.
It had no published answer. Independent replay validated its 5,375-step
trace. The [certificate log](results/certificates-bf3de48.csv) covers 89 SAT
and 143 UNSAT results. The 231 other certificates matched previous checks.
The two hardest published time groups gained 13 and 5 solves, at 1.25×
and 1.09× respectively. Total time increased by 90.14 s from the preceding
run despite the extra solve. Of 41 slower common solves, four crossed both
slowdown thresholds. Three [paired repeats](results/recheck-bf3de48-60.csv)
gave the following medians in seconds.

| Model | Baseline | Adaptive | Adaptation off |
| --- | ---: | ---: | ---: |
| bakery.3.prop1-func-interl | 2.32 | 2.77 | 2.96 |
| qflexpress_divfive-p65 | 2.48 | 3.18 | 2.37 |
| a19-p13 | 3.24 | 3.69 | 3.50 |
| cv32e40x-p567 | 17.55 | 26.64 | 21.49 |

`6ef8d39` postpones preprocessing for very large relational systems.
It propagates requirements from the validity bit, explores short paths
breadth first and uses SAT to complete and replay promising traces.
`Problem13_label23` and `Problem15_label37` finished in 37.48 s and 12.34 s.
The [certificate log](results/certificates-6ef8d39.csv) covers 91 SAT and
143 UNSAT answers, all matching previously verified certificates including
the two separately replayed traces. The hardest two groups gained 14 and
6 solves, at 1.29× and 1.10×. Of the 39 slower common solves, four met
both thresholds. The [repeat medians](results/recheck-6ef8d39-60.csv)
in seconds confirm a substantial slowdown on `p581`.

| Model | Baseline | Adaptive | Adaptation off |
| --- | ---: | ---: | ---: |
| dualflexpress_divfive-p133 | 3.44 | 3.06 | 2.76 |
| a19-p13 | 3.85 | 3.97 | 3.81 |
| cv32e40x-p581 | 33.26 | 55.78 | 37.78 |
| elevator_spec3_product19 | 26.08 | 24.99 | 32.14 |

`12a5954` tries a conflict-limited unrolling on the cone before introducing
internal signals. It reconstructs omitted inputs and initial values and
checks the trace on the original model. This recovered `cv32e40x-p767` in
17.01 s. Enabling sequential correspondence on small input-heavy cones
also brought `qflexpress_divfive-p65` down to 0.72 s versus 2.31 s on the
paired baseline. The [certificate log](results/certificates-12a5954.csv)
covers 92 SAT and 143 UNSAT answers, including 228 exact matches with
earlier verified certificates. Speedups in the two hardest groups were
1.29× and 1.10×.

A scheduling error allowed another full comparison to start during the
last part of this run. The timing is exploratory. Two subsequent overlapping
comparisons were stopped and excluded. After stopping the overlap we
[repeated](results/recheck-12a5954-60.csv) both flagged slowdowns. The
median for `elevator_spec3_product19` was 22.20 s versus 23.53 s on the
baseline. For `cv32e40x-p581`, the candidate timed out twice and took
59.91 s once. All baseline trials solved, with median 31.67 s. A complete
single run with zero lost solves therefore understates the risk near
the cutoff. Subsequent full comparisons use a shared file lock.

`cbd1d9a` introduces guarded word comparisons. We reran it after
`7364c86` under the same lock. It gained rast p14, p17 and p20 over
`12a5954` and lost `exit.3`, which returned in `df42786`. All 92 SAT and
145 UNSAT witnesses matched [previous checks](results/certificates-cbd1d9a.csv).
The two hardest groups gained 16 and 7 solves over the paired baseline.
Of 28 slower common solves, [three warranted repeats](results/recheck-cbd1d9a-60.csv).
Median baseline and candidate times were 5.53 and 5.59 s for cal100,
0.47 and 0.81 s for qflexpress p39, and 29.14 and 36.39 s for p581.

The serial repeat of `df42786` ran after `d2bb893`. It retained all 161
baseline solves and added 77, with 15 gains over 60 s and 8 in the
unsolved group. The [certificate audit](results/certificates-df42786.csv)
matched all 92 SAT and 146 UNSAT witnesses to previous checks. Compared
with `12a5954`, it gained the three rast models, `sumt3` and `jm2006`
and lost `rocket_1937` and `ILA_Piccolo_LUI_sanity`. Both returned in
`d2bb893`. Of the 37 slower cases, [four met the repeat threshold](results/recheck-df42786-60.csv).
Median baseline and candidate times were 0.48 and 0.85 s for qflexpress
p39, 0.54 and 0.54 s for minepump spec3 product38, 34.90 and 52.19 s
for p581 (one candidate timeout), and 6.92 and 4.71 s for miter 110.

`d2bb893` combines three changes. Simulations propose guarded comparisons
and alignments on words. Samples of loop transitions suggest conserved
sums and conditional equalities. SAT checks initiation and proves the
inductive step for just the conditions used in the property proof. Finally,
when a frame dominates generalization work, the engine can skip an
intermediate retry and run sequential correspondence. For less concentrated
work it probes a concrete trace before restarting.

Relative to `12a5954`, this solved `rast-p14`, `rast-p17`, `rast-p20`,
`id_build`, `sumt3` and `jm2006`, and timed out on the previous solve
`exit.3.prop1-back-serstep`. Both paired binaries timed out on that model.
The [certificate log](results/certificates-d2bb893.csv) covers 92 SAT and
148 UNSAT answers. Of these, 238 matched previous checks on the same models.
Both `rast-p17` and `jm2006` lacked a published answer. The speedups by
increasing difficulty were 12.70×, 3.64×, 1.31× and 1.14×. The hardest
two groups gained 16 and 8 solves. At 60 s each, the 90 timeouts alone
cost 5,400 s against a 10× target of 1,128.41 s.

Thirty common solves were slower. The [four flagged cases](results/recheck-d2bb893-60.csv)
and [two historical regressions](results/history-d2bb893-60.csv) all
solved in every repeat. The medians below are in seconds. The remaining
slowdown on `p581` is substantially larger than the single run suggests.

| Model | Baseline | Adaptive | Adaptation off |
| --- | ---: | ---: | ---: |
| cal86 | 5.75 | 4.68 | 5.71 |
| qflexpress_divfive-p39 | 0.66 | 1.22 | 0.60 |
| minepump_spec2_product21 | 0.85 | 1.14 | 0.63 |
| minepump_spec3_product38 | 0.67 | 1.15 | 0.73 |
| cv32e40x-p567 | 15.27 | 12.42 | 16.33 |
| cv32e40x-p581 | 29.57 | 46.78 | 39.56 |


### A bounded search on the property cone

For wide constrained designs with many inputs, `9e426b2` unrolls the
simplified cone to depth eight and asks Kissat for a counterexample.
The engine restores missing signals and replays the trace on the
original system. A failed probe leaves IC3 responsible for the result.

Relative to `d2bb893`, both Ridecore BNE and SLL were new solves and
`exit.3` returned at 49.57 s. No previous solve was lost. Across the
four difficulty groups, speedups were 11.96×, 3.61×, 1.40× and 1.14×.
The last two groups gained 18 and 8 solves over the paired baseline.
The 87 timeouts cost 5,220 s, already above the 1,115.89 s target.
All 94 SAT and 149 UNSAT witnesses matched previous checks on the same
models in the [certificate audit](results/certificates-9e426b2.csv).

Thirty-four common solves slowed down. All [four flagged cases](results/recheck-9e426b2-60.csv)
solved in three repeats. Median paired times in seconds were 11.74 and
13.46 for cal135, 3.79 and 3.80 for dualflexpress p133, 5.88 and 5.54
for a19-p13, and 1.00 and 1.28 for minepump spec3 product38.


### Closing a projected set of valid states

`fd250e7` propagates reset assignments and enumerates successors of a
partially specified entry state with SAT. It checks initiation, safety and
closure, including re-entry from invalid states. The new solve was
`elevator_spec2_product25`. All 243 previous solves were retained.
The [certificate audit](results/certificates-fd250e7.csv) covers 94 SAT
and 150 UNSAT witnesses. The four speedups were 12.15×, 3.49×, 1.42× and
1.15×. The last two groups gained 19 and 8 solves over baseline.
The candidate total increased by 40.46 s while the paired baseline rose
by 152.97 s. The change in the ratio alone is too small to establish
a runtime improvement over `9e426b2`.

Twenty-seven common solves were slower. Only p581 crossed the repeat
threshold at 42.92 and 54.48 s. Its [repeat medians](results/recheck-fd250e7-60.csv)
were 49.42, 47.57 and 57.07 s for baseline, adaptive and adaptation off.
The last configuration timed out once. The observed spread and the
previous repeats warrant continuing to track p581.

### Probing deeper pipelines

`7364c86` probes depth 41 after reaching depth 32 on large constrained
machines and limits concentrated generalization work before retrying IC3.
It gained `veer_axi-p62` at depth 41 and lost `Problem13_label23` relative
to `fd250e7`. In [alternating repeats](results/history-7364c86-60.csv)
the earlier build solved the latter twice and the new build three times
(medians 39.39 and 37.02 s). The timeout did not repeat. The
[certificate audit](results/certificates-7364c86.csv) covers all 94 SAT
and 150 UNSAT answers. Speedups across the four groups were 12.31×, 3.67×,
1.41× and 1.13×. The last two gained 19 and 6 solves.

Twenty-nine common solves slowed down. The [six flagged repeats](results/recheck-7364c86-60.csv)
show a persistent slowdown on minepump spec3 product38. The baseline
timed out once on elevator spec3 product19. Times are medians in seconds.

| Model | Baseline | Adaptive | Adaptation off |
| --- | ---: | ---: | ---: |
| cal135 | 13.46 | 13.38 | 12.39 |
| cal86 | 5.89 | 5.32 | 8.74 |
| a19-p13 | 5.70 | 4.51 | 5.49 |
| minepump spec2 product21 | 3.61 | 3.21 | 2.97 |
| minepump spec3 product38 | 1.72 | 3.78 | 1.95 |
| elevator spec3 product19 | 25.84 | 28.39 | 31.66 |

### Register correspondence after reset

`25f4a85` identifies a two-stage reset and simulates the active phase
to suggest equalities among data registers. It checks entry and uses
SAT to find violations of preservation. Projecting the violating states
gives additional proof obligations for IC3 on the original transitions.
The proof includes the guarded equalities and the strengthening clauses.

All 244 previous solves returned, joined by cal103, cal157, cal188, cal191,
cal206 and cal211. All six additions passed the nine Certifaiger checks.
Five have no reference verdict in this dataset. The [certificate audit](results/certificates-25f4a85.csv)
covers 94 SAT and 156 UNSAT witnesses. The speedups by group were 12.18×,
4.11×, 1.42× and 1.23×, with 19 and 12 gains in the last two groups.
The 80 timeouts alone account for 4,800 of the 5,911.96 seconds.

Thirty-four common solves were slower. In [three alternating repeats](results/recheck-25f4a85-60.csv)
the median times for p581 were 50.24, 28.49 and 38.92 s for baseline,
adaptive and adaptation off. All three timed out on the last trial.
For elevator spec3 product19 the medians were 21.66, 38.59 and 23.78 s.
The last trial timed out on both candidate configurations. The host was
also running other experiments. The large variation limits comparisons
between separate runs. Logging showed that sequential correspondence
dominated the elevator case despite its one-step counterexample.

### Synchronized controller phases

`a5b7276` uses SAT to check a proposed pair of synchronized one-hot
controllers, including the idle self-loop. Each phase propagates constants
and register equalities. The proof is a disjunction of phase predicates
with the original safety condition. This solved miter 263 and 499.
All 94 SAT and 157 UNSAT results appear in the [certificate audit](results/certificates-a5b7276.csv).

The 35 miters together fell from 444.61 s to 271.48 s. Total candidate
time rose by 283.27 s, including a lost solve on p472. The two runs had
different concurrent loads, and the paired baseline also rose by 219.38 s.
This run therefore gives no evidence of an overall speedup over `25f4a85`.
Across the four difficulty groups the ratios against the paired baseline
were 15.19×, 3.39×, 1.38× and 1.24×. The last two groups gained 20 and
13 solves over the baseline.

Twenty-six common solves slowed down. The [three flagged cases](results/recheck-a5b7276-60.csv)
had median baseline and adaptive times of 2.81 and 2.72 s for dualflexpress
p133, 0.57 and 0.77 s for minepump spec3 product38, and 29.50 and 31.99 s
for p581. The baseline timed out once on p581. In [additional alternating
runs of p472](results/history-a5b7276-60.csv), `25f4a85` solved three times
with median 34.13 s, and `a5b7276` solved twice with median 51.22 s.
Disabling adaptation timed out three times. The new controller proof
does not run on this constrained problem. It remains a cutoff risk.

### Longer phase sequences and shared input prefixes

`7a03167` shares propagation across sibling input choices during relational
search. `9afe26e` checks phase-local register equalities with SAT for
longer controller cycles. The [audit](results/certificates-9afe26e.csv)
covers 94 SAT and 158 UNSAT results. The difficulty groups sped up by
13.26×, 4.06×, 1.43× and 1.28×. The two hardest groups gained 19 and 15
solves. Common solves sped up by 4.04× in total, with 26 slower cases.
The [flagged minepump case](results/recheck-9afe26e-60.csv) had medians
of 0.58 s for the baseline and 0.62 s for the candidate.

Relative to `a5b7276`, miter 52, Problem13 label23 and p472 finished,
but Piccolo LUI and Ridecore SLL timed out. In [alternating reruns](results/history-9afe26e-60.csv)
the older build solved LUI twice and the candidate three times, with
timeout-capped medians of 43.33 and 31.76 s. Each solved SLL twice
with medians of 38.65 and 41.03 s. Both are sensitive to load near the
deadline. Disabling adaptation timed out on all six runs.

### History registers for a controller period

`865185f` tracks which data is live in each phase. When local register
equalities are insufficient, the proof can sample inputs and live state
in auxiliary registers and express later data as functions of those samples.
Simulation proposes equivalent gates and SAT checks both implications.
Miter 10 finished in 39.58 s and miter 82 in 33.56 s. Neither had a
published answer in the competition CSV. Both passed all nine Certifaiger
obligations. For miter 82 we also checked the unsplit inductive obligation
separately from the phase partition. See the [94 SAT and 160 UNSAT
certificate hashes](results/certificates-865185f.csv).

Compared to `9afe26e` no solved model was lost, but total candidate time
increased by 17.56 s. The speedups over the paired baseline by difficulty
were 15.22×, 3.77×, 1.44× and 1.30×, with 19 and 17 additional solves
in the two hardest groups. There were 28 slower common solves. For
[a19-p13](results/recheck-865185f-60.csv), the median times were 2.95 s
for the baseline, 3.24 s for the candidate and 2.93 s with adaptation off.

### Short counterexamples on constrained circuits

`5947ee3` tries depths zero through six before sequential correspondence
on constrained circuits with many more inputs than registers. It caps
each SAT query at 500 conflicts and replays a candidate before returning.
Elevator spec3 product19 went from 43.06 s to 0.50 s and transmitter.10
from 14.81 s to 1.94 s. Ridecore SLL finished in 55.17 s and accounts
for the one extra solve over `865185f`. This particular change does not
apply to Ridecore. The [audit](results/certificates-5947ee3.csv) covers
95 SAT and 160 UNSAT results.

The four speedups were 14.24×, 4.09×, 1.43× and 1.30×. The last two
groups gained 20 and 17 solves. Across the 160 common solves the ratio
was 4.26×, with 33 slowdowns. In [three alternating repeats](results/recheck-5947ee3-60.csv)
dualflexpress divthree p151 and a19-p13 had lower candidate medians
(1.35 vs 1.98 s and 3.34 vs 4.11 s). Minepump spec2 product21 remained
slower at 0.66 vs 0.54 s, with adaptation off at 0.56 s.

### Simultaneous register correspondence

`71d7ff9` proposes classes of signed registers with compatible initial
values. Simulation and SAT counterexamples split these classes until
the remaining equalities are jointly inductive. On p472 the elapsed time
fell from 54.02 to 14.70 s. The solved set stayed unchanged and candidate
time fell by 84.85 s. The unrounded overall speedup is 1.998×.
The [certificate audit](results/certificates-71d7ff9.csv) covers 95 SAT
and 160 UNSAT answers.

Group speedups were 15.17×, 4.31×, 1.43× and 1.32×, with 20 and 17
extra solves in the last two groups. Common solves sped up by 4.22× in
total. Of the 29 slowdowns, three qualified for [alternating repeats](results/recheck-71d7ff9-60.csv).
Median times for cal86 were 6.27 and 5.09 s, and for xepic a17-p6
5.99 and 5.86 s. Minepump spec2 product21 again took longer with
adaptation, at 1.85 vs 1.45 s. Disabling adaptation took 1.12 s.

### Backward cones and shallow search

`1ecf050` builds a separate cone at each frame of the bounded SAT query
and keeps constraints at every frame. Ridecore SLL fell from 47.15 to
26.62 s, while BNE rose from 20.50 to 23.73 s. The [audit](results/certificates-1ecf050.csv)
covers 95 SAT and 159 UNSAT answers. The four difficulty groups sped up
by 15.65×, 4.53×, 1.46× and 1.32×. The last two gained 19 and 17 solves.

The candidate was slower on 27 common solves. In [alternating repeats](results/recheck-1ecf050-60.csv)
a19-p13 took 4.27 vs 4.78 s and minepump spec3 product38 still took
1.21 vs 0.73 s. The latter took 0.68 s with adaptation disabled. The
single loss relative to `71d7ff9` was rocket_1937. In [three extra
repeats](results/history-recheck-1ecf050-60.csv) both solved it every
time, with medians of 42.09 s for `71d7ff9` (base column) and 38.49 s
for `1ecf050`. Disabling adaptation timed out in all three trials.

### Relational input selection

`cd9fa3c` propagates partial input words before constructing the SAT
problem and leaves inputs driving state bits free. If that search fails,
the solver tries both entry branches and looks for another word that
determines a successor for multiple values. It then explores that input
by breadth first search. Every trace must replay on the source circuit.

Problem05 labels 42 and 43 fell from about 20 s each to 1.24 and 1.05 s.
Problem05 label47 and Problem12 label00 were new solves at 11.39 and
22.85 s. Rocket_1937 and Piccolo LUI returned under the deadline at
45.46 and 39.51 s. Neither uses this input selection.
The [audit](results/certificates-cd9fa3c.csv) covers 97 SAT and 161 UNSAT
answers. The four speedups were 15.39×, 5.15×, 1.56× and 1.33×, with
22 and 17 extra solves in the hardest two groups. All eight sources
improved in aggregate. The ratio excluding mann was 1.79×. With 72
timeouts, the timeout charge alone was 4320 s against a 1110.23 s
budget for 10×.

Of 29 slower common solves, two met the [recheck threshold](results/recheck-cd9fa3c-60.csv).
Minepump spec3 product38 remained slower at 2.58 vs 1.46 s. On p581,
two of three candidate runs timed out, compared with one timeout each
for the baseline and adaptation disabled. The capped medians were
60.00, 36.71 and 38.03 s respectively.


### When to continue generalization

We rejected `3913ba1` as a default. It increased the effort spent blocking
counterexamples to generalization (CTGs) when a single backward step
reached at least half the registers. This bypassed useful concrete path
searches. Compared with `cd9fa3c` it lost five mann models, Piccolo LUI
and p581 and gained none. The timing job was interrupted after 228 complete
pairs. We kept those pairs and ran the remaining 102 in the original order
with the same schedule and deadline. The [audit](results/certificates-3913ba1.csv)
covers 92 SAT and 159 UNSAT answers. The four difficulty groups sped up by
14.56×, 3.34×, 1.53× and 1.29×. The last two gained 22 and 17 solves.

There were 34 slower common solves. In [repeats against the baseline](results/recheck-3913ba1-60.csv)
the candidate missed both lost depth-16 arbitration cases all three times.
Baseline medians were 24.88 and 48.94 s. The p581 medians were 38.43 s
on the baseline and 34.67 s on the candidate. Two other slowdowns persisted,
with 5.45 vs 14.77 s for n4 w128 d8 and 3.82 vs 5.55 s for a19-p13.
In [repeats against cd9fa3c](results/history-recheck-3913ba1-60.csv),
the candidate missed the other three lost mann models on every trial,
while Piccolo LUI completed in all three.

`bdedf8f` limits the larger CTG allowance to properties that initially
read fewer than a quarter of the registers. It also favors simple literal
deletion on weakly initialized machines with wide inputs. The five mann
cases returned in 0.40–1.60 s. Piccolo LUI took 33.95 s and p581 took
53.17 s. Neither version solved p568 within the timed run. The [audit](results/certificates-bdedf8f.csv)
covers 97 SAT and 159 UNSAT answers. The four ratios were 13.28×, 4.56×,
1.50× and 1.26×, with 21 and 16 extra solves in the last two groups.
The speedup excluding mann was 1.73×.

Of 34 slower common solves, three met the [recheck threshold](results/recheck-bdedf8f-60.csv).
The p428 medians were 1.44 vs 1.41 s. Qspiflash p133 took 3.19 vs 4.29 s
and minepump spec2 product21 took 1.28 vs 1.40 s. Turning off adaptation
took 3.24 and 0.82 s respectively.

Relative to `cd9fa3c`, the timed run lost rocket_1937 and initial-output
miter 10 and gained none. Both versions solved both models in every
[extra trial](results/history-recheck-bdedf8f-60.csv). Medians changed
from 51.43 to 36.24 s and from 23.86 to 25.80 s respectively. Turning
adaptation off timed out all six times. These extra trials do not replace
the two timeouts in the full comparison.

### Short lookahead and large memories

`1d160e5` uses a two-frame SAT window to find deep traces in relational
models. A legal next state can have no legal successor. We therefore ask
for a continuation before committing the first step, then try to reach
the bad output from there. The original circuit verifies the entire trace.
This found a depth-513 counterexample for floodmax.5_overflow in 1.20 s.
For large weakly initialized circuits with narrow inputs, contextual
generalization chooses how much effort to spend blocking CTGs.
Rocket_1937 took 17.37 s and initial-output miter 10 took 39.03 s.

Compared to `cd9fa3c` the candidate added floodmax and p568 (53.65 s)
and lost none. The [audit](results/certificates-1d160e5.csv) covers
98 SAT and 162 UNSAT answers. The four groups sped up by 14.59×,
5.10×, 1.66× and 1.31×, with 23 and 17 extra solves in the two hardest
groups. The ratio without mann was 1.83×. Of 36 slower common solves,
three qualified for [repeats](results/recheck-1d160e5-60.csv).
Collision took 0.99 vs 1.01 s, cal86 took 4.93 vs 5.34 s and p581
took 43.04 vs 60.00 s. The latter timed out twice on both the candidate
and the candidate with adaptation disabled, and once on the baseline.

### Returning to synchronization points

`fa5d0bb` includes the bounded return proof. If two controllers can
progress at different rates, the proof checks that all executions from
a synchronization point stay safe and return to one within the bound.
The certificate records the intermediate states and inputs. This
established safety for [gcd_2_4](witnesses/README.md) and diffeq_1_4.
The version also tries contextual generalization on a concrete retry
after prolonged blocking at depth 12 or deeper.

The [audit](results/certificates-fa5d0bb.csv) covers 98 SAT and 158 UNSAT
answers. Group ratios were 8.26×, 3.78×, 1.62× and 1.31× with 24 and 16
extra solves in the last two groups. Excluding mann gives 1.73×.
Of 46 slower common solves, 15 qualified for [rechecks](results/recheck-fa5d0bb-60.csv).
Fourteen were output miters and 13 of these still had higher medians.
For example, miter 471 took 3.07 vs 7.16 s. A new probe can spend time
trying a long return proof before a cheaper controller proof succeeds.

Six solves from `1d160e5` timed out here. In [three further pairs](results/history-recheck-fa5d0bb-60.csv)
per model, the new binary solved all six on every attempt. For p568,
p581, p608, p667 and initial-output miters 10 and 82 the medians in
seconds were 42.85 vs 37.36, 29.06 vs 29.58, 15.83 vs 17.44,
27.87 vs 19.79, 30.02 vs 34.27 and 29.20 vs 26.04 respectively.
These repeats are diagnostic. The table charges all six timeouts.

### Reusing failed pushes

`0be24b7` remembers the predecessor of a failed push on small circuits.
The solver can skip a retry if the same predecessor satisfies every new
clause in the frame. The [audit](results/certificates-0be24b7.csv)
covers 98 SAT and 163 UNSAT answers. The four ratios were 8.78×, 4.47×,
1.65× and 1.33×, with 24 and 18 gains in the two hardest groups. The
ratio without mann was 1.80×. The total remains slower than `1d160e5`.

Of 45 slower common solves, 12 qualified for [rechecks](results/recheck-0be24b7-60.csv).
All 11 flagged output miters had higher medians. For example, miter 410
went from 5.67 to 11.73 s. The remaining model, minepump product21,
took 1.02 vs 1.07 s. The only solve lost relative to `1d160e5` was p568.
It finished on both versions in all [three pairs](results/history-recheck-0be24b7-60.csv)
with medians of 38.52 vs 47.55 s.

### Checking compressed reachable sets

`20cc4dd` builds a decision diagram from the state set explored on a
one-hot controller. It verifies the initial states, safety and closure
against the original transition relation. Compared with `0be24b7`,
microban_143_2 now finished in 6.26 s and p568 returned in 47.42 s.
The latter falls outside this controller search and varied on repeats.
Microban_141_2 took 0.26 s vs 42.11 s on the paired baseline.

The [audit](results/certificates-20cc4dd.csv) covers 98 SAT and 165 UNSAT
answers. The four group ratios were 9.15×, 5.22×, 1.76× and 1.36×, with
25 and 18 extra solves in the two hardest groups. The ratio without mann
was 1.89×. The 67 timeouts alone cost 4020 s. The 10× target would allow
1119.34 s for the entire suite in this run.

Of 49 slower common solves, 15 qualified for [rechecks](results/recheck-20cc4dd-60.csv).
All 12 flagged output miters still had slower medians, including miter 410
at 5.78 vs 9.46 s. The other three were brp2.3 at 8.49 vs 11.43 s,
fib_05 at 16.67 vs 19.07 s, and minepump product25 at 0.67 vs 0.87 s.
With adaptation off the respective medians were 9.86, 13.86 and 0.69 s.

### Avoiding one-way reset searches and mutating free initial states

`1bed30a` avoids the bounded return probe when a register permanently
leaves its initial value. It also looks for shift registers feeding
the property. It mutates free bits in the initial state, favoring longer
runs of high values at the driver. The 229-step ponylink trace was found
in 2.78 s. The [audit](results/certificates-1bed30a.csv) covers 99 SAT
and 164 UNSAT answers. The four groups sped up by 14.47×, 5.09×, 1.80×
and 1.34× with 26 and 18 gains in the two hardest groups. Without mann,
the ratio was 1.91×.

The count of slower common solves fell from 49 to 30. No output miter
met the [recheck threshold](results/recheck-1bed30a-60.csv). The two
remaining flags were a19-p13 (2.99 vs 3.65 s, 3.22 s with adaptation
off) and minepump product21 (0.58 vs 0.74 s, 0.56 s with adaptation off).
Compared to `20cc4dd`, ponylink was gained and p568 timed out. Both
versions solved p568 in all [three repeats](results/history-recheck-1bed30a-60.csv)
with medians of 42.12 vs 43.53 s. These small changes in the total are
within the variation seen on a single near-cutoff model.

### Slicing phase-local logic and replaying sweep counterexamples

`fbde732` computes constants per phase before walking the cone backwards.
It reuses SAT counterexamples to reject additional equivalence candidates
in the same sweep. The solved set was unchanged. The [audit](results/certificates-fbde732.csv)
covers 99 SAT and 164 UNSAT answers. The four ratios were 13.13×,
5.05×, 1.80× and 1.36×, with 26 and 18 gains in the last two groups.
Removing mann left a 1.92× speedup. The 161 common solves sped up 4.57×.

Of the 29 slower common solves, five triggered [rechecks](results/recheck-fbde732-60.csv).
Median times rose on brp2.3 (9.94 to 12.23 s) and minepump products
25 and 38 (0.74 to 0.91 s and 1.17 to 1.44 s). Disabling adaptation
gave 8.31, 0.59 and 0.76 s respectively. Product24 improved on repeat.
On p581 the median rose from 40.15 to 41.02 s and the candidate timed
out once in three trials. That solve remains sensitive to load.

### Proving shared selection logic with decision diagrams

`4d251b1` ignores inputs of products disabled in a control phase.
For two selectors that share a large data bus, the equivalence sweep can
use bounded decision diagrams when SAT runs out of conflicts. The one
new solve was initial output miter 95 at 36.02 s. See the
[proof](witnesses/) and [audit](results/certificates-4d251b1.csv) for
99 SAT and 165 UNSAT answers. All previous solves were retained.

The four ratios were 13.80×, 5.00×, 1.79× and 1.38×. The last two groups
gained 26 and 19 solves. Without mann the speedup was 1.93×. Common
solves sped up 5.08× in aggregate. Of 27 slower common solves, three
triggered [rechecks](results/recheck-4d251b1-60.csv). Their medians
in seconds were as follows.

| Model | Baseline | Candidate | Adaptation disabled |
| --- | ---: | ---: | ---: |
| qspiflash dualflexpress divfive p130 | 0.076 | 0.299 | 0.076 |
| fib_05 | 13.05 | 14.83 | 12.98 |
| a19-p13 | 2.70 | 3.08 | 2.68 |

The 66 timeouts alone cost 3960 s against a 10× budget of 1127.67 s.
Even with zero cost on all solved models, at least 48 more timeouts
would need to become solves in this comparison.

### Small successor sets and two overly aggressive probe limits

`ad294a7` enumerates small, fully initialized machines with up to four
inputs. On fib_05 it found a closed set of 325 states in 0.22 s versus
15.11 s for the baseline. The [audit](results/certificates-ad294a7.csv)
covers 98 SAT and 165 UNSAT answers. The four ratios were 7.09×, 5.05×,
1.76× and 1.38×, with 25 and 19 gains in the two hardest groups. Without
mann the speedup was 1.89×.

Relative to `4d251b1`, p568 returned but a16-p1 and gcd_2_3 timed out.
Both losses reproduced in all [three repeats](results/history-recheck-ad294a7-60.csv)
against medians of 0.29 and 0.45 s. Skipping an already safe depth
also disabled a later lookahead. A per-state split limit stopped a
productive ternary search. The subsequent changes in `99975f9` and
`c3066e1` address those two causes.

Of 33 slower common solves, four triggered [rechecks](results/recheck-ad294a7-60.csv).
Medians rose from 7.16 to 9.22 s on brp2.3 and from 0.53 to 0.70 s
on minepump product38. With adaptation off they were 7.09 and 0.52 s.
The other two flags reversed on repeat, from 1.04 to 1.01 s on
dblclockfft p229 and from 10.08 to 6.82 s on p567.

### Recovering both lost solves

With the two probe fixes, a16-p1 returned SAT in 0.45 s and gcd_2_3
returned UNSAT in 0.28 s. All 162 baseline solves were retained and
the [witness audit](results/certificates-c3066e1.csv) covers all 99 SAT
and 166 UNSAT answers. Common solves took 6.03× less time in aggregate.
The four group speedups were 16.03×, 5.54×, 1.82× and 1.41×. The two
hardest groups gained 26 and 19 solves. Excluding mann gives 1.98×.

Of 35 slower solves, two exceeded both regression thresholds. In the
[three repeats](results/recheck-c3066e1-60.csv), brp2.3 rose from a
median of 7.08 to 9.18 s and a19-p13 rose from 2.75 to 2.99 s.
Disabling adaptation gave 6.97 s and 2.69 s respectively. The 65
remaining timeouts account for 3900 s of the total, already more than
three times the 1110.87 s budget.

### Weighted comparison of a geometric sum

`042694b` recovers a modular equality from the difference of two
64-bit words. It checks every coefficient before using the equality to
justify a guarded invariant. The new solve, geo2-ll2, took 1.29 s.
The [witness](witnesses/README.md) and [audit](results/certificates-042694b.csv)
cover the new proof and all 262 timed answers respectively (98 SAT,
164 UNSAT). The four group ratios were 12.96×, 4.04×, 1.58× and
1.34×, with 26 and 18 gains in the two hardest groups. Removing mann
gives 1.78×.

Four solves from the previous version timed out. Each completed in
all [three repeated pairs](results/history-recheck-042694b-60.csv).
Medians in seconds are shown below. This does not undo any deadline
misses in the reported totals.

| Model | c3066e1 | 042694b |
| --- | ---: | ---: |
| Problem13_label23 | 17.50 | 15.11 |
| cv32e40x-p568 | 39.65 | 42.86 |
| cv32e40x-p581 | 17.46 | 17.30 |
| initial output miter 95 | 19.68 | 13.83 |

32 common solves slowed down. Four qualified for [rechecks against
036f363](results/recheck-042694b-60.csv). Three had higher medians
on repeat, brp2.3 (7.14 to 9.35 s), qflexpress divfive p39 (0.46 to
0.72 s) and a19-p13 (2.79 to 3.07 s). The fourth, xepic_a17-p6,
went from 2.81 to 1.74 s in the repeat.

### Shift-and-add multiplication

`c40b9b5` recovers the two factors of a product using the coefficients
on the low-order bits. It checks the entire polynomial, then abstracts
the multiplier logic and proves the control flow, shift bound and
conservation of the total product. The [published proof](witnesses/README.md)
matches the release witness for prodbin-ll at bound 50 (1.69 s).
Geo2-ll2 finished in 1.06 s. The four misses relative to the previous
run of `c3066e1` also returned, including p568 at 54.10 s. The [audit](results/certificates-c40b9b5.csv)
covers 99 SAT and 168 UNSAT answers. 266 witnesses matched previously
verified files byte for byte.

The speedups grouped by official rIC3 time were 16.81×, 5.70×, 1.84×
and 1.49×. The two hardest groups gained 26 and 21 solves. Excluding
mann gives 2.05×. Of 29 slower common solves, three triggered
[rechecks](results/recheck-c40b9b5-60.csv). Medians for bakery rose
from 2.11 to 2.15 s, brp2.3 from 6.99 to 9.04 s and a19-p13 from
2.66 to 2.89 s. With adaptation disabled the corresponding medians
were 2.08, 6.90 and 2.56 s.

The 10× budget was 1110.23 s. The 63 timeouts alone cost 3780 s.
Even with negligible solve times at least 45 more timeouts would have
to become solves.

### Equal input registers with different output enables

`101bc09` strengthens the predecessor check with 64 pairs of register
equalities on mul1. The next-state equalities must hold under every
control valuation, including the case where only one output updates.
The [mul1 witness](witnesses/README.md) is identical to the one generated
by this release. The [audit](results/certificates-101bc09.csv) covers
99 SAT and 169 UNSAT answers. The independent checker verified the 322
substitutions in the induction miter and all eight control cases.

All 267 solves of `c40b9b5` returned, and mul1 finished in 2.10 s.
Despite the additional solve, aggregate speedup fell from 2.39× to
2.36×. The four group ratios were 14.62×, 5.23×, 1.80× and 1.51×.
The two hardest groups gained 26 and 22 solves. Excluding mann gives
2.03×. The 62 timeouts cost 3720 s against a 10× budget of 1116.44 s.

26 common solves were slower and three triggered [rechecks](results/recheck-101bc09-60.csv).
Median times rose from 1.02 to 1.16 s for collision.1 and from 0.58 to
1.17 s for minepump product24. The third, butterfly ck1 p428, went
from 1.06 to 1.04 s. With adaptation off, the medians were 1.34,
1.10 and 1.17 s respectively.

### Retrying pushes in small frames

`120d123` delays witness caching until a frame has at least 64 lemmas
on unconstrained systems with fewer than 128 inputs and 65–511 latches
after simplification. The [three-run comparison](results/witness-recheck-120d123-60.csv)
uses `101bc09` as the control. Median times in seconds for the control,
the change and adaptation disabled were 9.67, 4.41 and 7.27 for brp2.3,
2.26, 2.17 and 2.32 for bakery.3, and 1.14, 0.71 and 0.91 for collision.1.

Against `036f363`, 27 common solves slowed down. None exceeded both
thresholds for [rechecks](results/recheck-120d123-60.csv). The group
ratios were 14.91×, 5.19×, 1.78× and 1.48×. The two hardest groups
gained 26 and 22 solves. Excluding mann gives 2.01×. The
[audit](results/certificates-120d123.csv) verified 99 SAT and 168 UNSAT
answers. The 63 timeouts cost 3780 s against a 10× budget of 1125.70 s.

Compared with `101bc09`, p568 went from 59.32 s to a timeout.
[Three alternating reruns](results/history-recheck-120d123-60.csv)
gave 26.67 s, timeout and 54.92 s for the previous version, and
27.27 s, 47.08 s and 41.74 s for this version. Disabling adaptation
timed out three times. The constrained model does not use the changed
cache threshold. The lost solve remains in the full run.

### Closing exceptions to post-reset register correspondence

`a105175` splits register classes on counterexamples to their equality
at reset exit. For large sets of candidate pairs it learns exclusions
from the entry image, then checks each exclusion again on the active
transition relation. On cal222 this took 8.62 s. All nine certificate
obligations passed, including a split inductive check and ABC equivalence
for the transition. The [audit](results/certificates-a105175.csv)
covers 99 SAT and 170 UNSAT answers.

All previous solves returned. The other gain was p568 at 50.40 s.
The four group ratios were 14.28×, 5.60×, 1.80× and 1.51×. The two
hardest groups gained 26 and 23 solves. Excluding mann gives 2.05×.
With 61 timeouts, the charge for timeouts alone is 3660 s against
the 1120.53 s target.

Of 28 common solves that slowed down, five triggered
[rechecks](results/recheck-a105175-60.csv). The median for cal86
improved from 4.11 to 3.78 s. Four remained slower. Times rose
from 2.64 to 2.85 s for a19-p13, from 0.48 to 0.68 s and from
0.36 to 0.41 s for minepump spec2 products 21 and 25, and from
0.51 to 0.68 s for spec3 product 38. With adaptation disabled,
medians for these four were 2.60, 0.48, 0.37 and 0.51 s.


## Control partitions and long counter runs

`1ffe145` first looks for two-step predecessors in a relaxed circuit.
A SAT assignment selects a control case. Unit propagation and a new
SAT query over restored definitions must exclude that case before it
can be blocked. The check also rules out depths zero and one from
initial states. This solved both copies of Problem15_label58 and
Problem19_label01 in 20, 27 and 39 cases. All previous solves returned.
The [audit](results/certificates-1ffe145.csv) covers 99 SAT and 173
UNSAT answers. For the three new induction proofs, all nine Certifaiger
obligations passed. Transition was reduced by local truth tables, then
checked with ABC. The [Rust checker](../examples/check_transition.rs)
independently reproduced the reductions and declined a corrupted miter.
Inductive passed Kissat under both signs of the split variable.

Twenty-five common solves were slower. In the [rechecks](results/recheck-1ffe145-60.csv)
both flagged cases improved by median time. Collision went from
0.82 to 0.60 s and cal86 from 4.13 to 3.81 s. The two hardest groups
gained 28 and 24 solves. Excluding mann gave 2.10×.

`eb60923` checks affine counter runs at every offset using symbolic
time. It found a 10,000,003-step counterexample on Mono6_1 in 0.85 s.
Independent simulation of the 1,320,000,637-byte witness took 148.89 s
outside the timing run. The [audit](results/certificates-eb60923.csv)
covers 100 SAT and 173 UNSAT answers. All previous solves returned,
but aggregate time rose by 11.56 s. The four group ratios were
16.02×, 5.65×, 1.83× and 1.55×. The two hardest groups gained 28 and
25 solves. Excluding mann gave 2.08×. The 57 timeouts alone cost 3420 s
against a total target of 1110.67 s.

The [two flagged models](results/recheck-eb60923-60.csv) recovered
in three alternating repeats. Medians for butterfly ck1 p428 went from
0.788 to 0.780 s and qspiflash dualflexpress p133 from 2.540 to 2.357 s.
A [second set of repeats](results/recheck-all-eb60923-60.csv) with
`recheck.py --all-slower` covered all 31 slower models. Twenty still
had higher medians, totaling 1.27 s of positive differences. The
largest increase was qspiflash qflexpress p39, from 0.459 to 0.710 s.
Disabling adaptation gave 0.447 s. Minepump spec2 product21 rose from
0.481 to 0.685 s and spec3 product38 from 0.511 to 0.676 s. These
post-selected repeats do not replace the single-trial totals.


## Multiple exits and relational induction

`5e6f1ef` restricts the search to a possible loop header beginning
at depth two. It queries the property before each restriction and
checks complete traces on the original model. This found the depth
16 counterexample in pals_lcr.7.1 + Problem12_label01 in 8.07 s.
The [audit](results/certificates-5e6f1ef.csv) covers 100 SAT and
172 UNSAT results. Twenty-seven common solves took longer than on
036f363. [None](results/recheck-5e6f1ef-60.csv) crossed both the
20% and 0.5 s thresholds. The two hardest groups gained 27 and 26
solves, with ratios of 1.88× and 1.62×. Excluding mann gave 2.14×.

Two models solved by eb60923 timed out. In [three alternating
repeats](results/history-recheck-5e6f1ef-60.csv), `base` is eb60923
and `new` is 5e6f1ef. Median time rose from 49.98 to 51.11 s on
pals_lcr.3 + Problem12_label00. Both builds solved all three repeats.
On cv32e40x-p568 the median rose from 40.97 to 56.70 s with one new
timeout. Its 18 constraints exclude the new branch search, which
requires an unconstrained relation. Both builds produced identical
proofs in separate certificate runs. The cause of the timing variation
remains uncertain. With adaptation disabled, all six runs timed out.

`0a8acff` reuses depths 0 through 5 checked by IC3, excludes an error
at depth 6 from the original initial states, then rules out all
seven-step paths ending in an error from any starting state. This
solved pals_opt-floodmax.4 in 23.92 s. All nine certificate obligations
passed. The [audit](results/certificates-0a8acff.csv) covers 100 SAT
and 173 UNSAT answers. All 272 solves from 5e6f1ef returned. The two
earlier losses with respect to eb60923 still timed out. The two hardest
groups gained 27 and 26 solves compared with 036f363. Excluding mann
gave 2.13×. Aggregate candidate time rose by 35.75 s.

Of 31 common solves taking longer than on 036f363, qspiflash
dualflexpress p133 crossed both thresholds at 3.44 versus 4.47 s.
In the [repeats](results/recheck-0a8acff-60.csv) its median
fell from 2.94 to 2.70 s. Disabling adaptation gave 2.71 s.


## Deferring speculative work

`26129c8` skips state enumeration when preprocessing leaves no
registers. It defers bounds and counterexample probes on small
relations and retries more pushes on narrow concrete systems.
The [audit](results/certificates-26129c8.csv) covers 101 SAT and
173 UNSAT answers. All solves from 0a8acff returned. Problem12_label00
also finished in 57.03 s. It uses the same branch order as 0a8acff.
The two hardest groups gained 28 and 26 solves and had speedups of
1.88× and 1.60×. Excluding mann gave 2.16×.

The [flagged repeats](results/recheck-26129c8-60.csv) confirmed slower
medians on a19-p13 (4.54 to 4.82 s) and minepump spec2 product25
(0.77 to 1.19 s). In a separate [repeat of all 25 slower cases](results/recheck-all-26129c8-60.csv)
13 medians remained higher. Their positive differences summed to
0.85 s. Those same two models accounted for 0.74 s. The 56 timeouts
cost 3360 s, already three times the 1119.89 s target.


## Trying concrete branches before partitioning

For multi-exit programs, `60dcd3c` tries concrete execution of the
second component before partitioning. Problem12_label00 fell from
57.03 to 19.47 s. The only additional solve over 26129c8 was p568
at 57.36 s. It does not use the changed branch order and remains
close to the timeout. The [audit](results/certificates-60dcd3c.csv)
covers 101 SAT and 174 UNSAT answers. The two hardest groups gained
28 and 26 solves with speedups of 1.96× and 1.64×. Excluding mann
gave 2.23×.

The [flagged repeats](results/recheck-60dcd3c-60.csv) confirmed a
minepump spec2 product25 regression from 0.358 to 0.612 s.
[Repeating all 19 slower cases](results/recheck-all-60dcd3c-60.csv)
gave nine higher medians, with positive differences totaling 0.361 s.
The same minepump model rose from 0.369 to 0.619 s and took 0.365 s
with adaptation disabled. The 55 timeouts alone cost 3300 s.


## Sampling changes in the register projection

`6151a96` proves that inactive steps leave the retained registers
unchanged. An 18-sample window covers arbitrary starts as well as all
short initial prefixes. The [certificate audit](results/certificates-6151a96.csv)
covers 101 SAT and 173 UNSAT results. The two hardest groups gained 29
and 25 solves with speedups of 1.99× and 1.64×. fastfir p45 finished in
28.09 s. p10 still timed out.

Compared with 60dcd3c, Problem19_label01 and p568 timed out. All three
[paired repeats](results/history-recheck-6151a96-60.csv) solved both
with 6151a96. Problem19_label01 had medians of 36.54 and 34.51 s.
p568 had medians of 41.12 and 42.07 s, including one 60dcd3c timeout.
Disabling adaptation timed out in all six runs.

The [threshold repeats](results/recheck-6151a96-60.csv) did not
reproduce the slowdowns on cal86 or p567. Among
[all 25 slower cases](results/recheck-all-6151a96-60.csv), twelve
had higher medians, totaling 0.378 s of positive differences.
minepump spec2 product25 accounted for 0.273 s.


## Stored words and backward history construction

`50060f3` includes the word predicate abstraction introduced by
`221ffad`. It solved fifo-p0 in 2.97 s. The independent
[audit](results/certificates-50060f3.csv) covers 101 SAT and 177 UNSAT
answers, including fifo-p0 which has no reference answer. It also
covers fastfir p10 (54.88 s) and p45 (41.14 s). When the MIC count
reaches 1024 by depth 7, the engine can try sampled induction earlier.
The formula now starts at the bad output and builds history backwards.
The certificate separates preservation of history from the safety check.

Problem19_label01 and p568 returned at 35.38 and 43.36 s. All solves
from 6151a96 returned. The total rose by 59.08 s despite four more
solutions. The two hardest groups gained 30 and 27 solves with 1.92×
and 1.63× speedups. Excluding mann gave 2.19×.

The [flagged repeats](results/recheck-50060f3-60.csv) did not confirm
the slowdown on cal90. a19-p13 took 2.67 versus 2.86 s. In the
[repeat of all 21 slower cases](results/recheck-all-50060f3-60.csv)
nine medians remained higher. Their positive differences totaled 0.582 s.
The largest were minepump spec2 product25 (0.359 to 0.622 s) and a19-p13
(2.669 to 2.894 s). Disabling adaptation gave 0.359 and 2.624 s.

## Gate encoding cache and CTG on compact relations

`e61d637` includes the order-preserving CNF cache from `c2ffe56` and
keeps recursive generalization on compact, input-heavy designs with
few initialized bits. A separate differential pass on 330 inputs found
identical variable maps, clause order and dependencies. The sum of the
encoding times fell from 61.90 to 22.20 s in that pass. It always ran
the old encoder first. The end-to-end total increased by 40.32 s.
The [audit](results/certificates-e61d637.csv) covered all 101 SAT and
174 UNSAT results. The two hardest groups gained 28 and 27 solves.

All three losses relative to 50060f3 were timeouts.
[Three repeats](results/history-recheck-e61d637-60.csv) with 50060f3
as base gave the following medians in seconds.

| Model | 50060f3 | e61d637 | e61d637 with adaptation off |
| --- | ---: | ---: | ---: |
| fastfir p10 | 30.89 | 20.38 | 60 |
| fastfir p45 | 23.30 | 33.88 | 60 |
| cv32e40x p568 | 33.88 | 35.12 | 60 |

The new binary solved all three in every repeat. The old binary timed
out once on p45. The [flagged comparison](results/recheck-e61d637-60.csv)
against 036f363 did not confirm a slowdown on qspiflash p133.
Of [all 17 slower models](results/recheck-all-e61d637-60.csv),
ten retained a higher median. The positive differences totaled 0.294 s,
including a19-p13 at 2.675 versus 2.879 s.

## Verified phase splitting in sampled induction

`37269d9` recovered fastfir p10 and p45 in 27.46 and 19.01 s after
splitting the sampled suffix by its final phase. Both were already
solvable in some runs with e61d637. The [audit](results/certificates-37269d9.csv)
covers 101 SAT and 175 UNSAT answers. The two hardest groups gained 30
and 26 solves at 2.02× and 1.66×. p568 still timed out.
Problem19_label01 was the only new timeout relative to e61d637.
It returned in all [three repeats](results/history-recheck-37269d9-60.csv),
at a median of 20.05 s with e61d637 and 19.52 s with 37269d9.

Among the [flagged slowdowns](results/recheck-37269d9-60.csv) against
036f363, bakery.3 and minepump spec2 product21 did not repeat.
In [three repeats for all 26 slower models](results/recheck-all-37269d9-60.csv),
eight medians stayed higher. The positive differences totaled 0.320 s,
of which a19-p13 accounted for 0.241 s.

## Equivalence sweeps and incremental assignment

`00737e8` contains the SAT change from `bbdaff5` and the matching
update in control region search. Solvers skip the clause sweep until
they register the first nontrivial equivalence. A data move changes
only one row of the assignment problem. The search now retains the
optimal assignment and column potentials at each queued state. This
trades extra memory for a single augmenting path per successor.

The [audit](results/certificates-00737e8.csv) covers all 101 SAT and
177 UNSAT answers. For Problem19_label01 a separate certificate run
produced a byte-identical copy of the previously verified proof.
All solves from 37269d9 returned. Problem19_label01 and p568 also
finished at 43.45 and 32.94 s. Both are sensitive to host load.
The hardest groups gained 30 and 27 solves, at 2.05× and 1.69×.
xsokoban level 73 took 5.61 s. All seven previous xsokoban timeouts
remained unresolved.

The [flagged repeats](results/recheck-00737e8-60.csv) confirmed a19-p13
at 4.85 vs 5.68 s but did not confirm cal86. In a separate
[repeat of all 18 slower models](results/recheck-all-00737e8-60.csv)
five medians remained higher, totaling 0.078 s of positive differences.
a19-p13 did not regress in that repeat.


## Pruning two-step control cases and deferring global reductions

`b31f656` removes clauses outside the remaining cones after unit propagation
in two-step case enumeration. It includes the wide-input preprocessing
change from `f0c7e3f`. The same 278 models as in 00737e8 finished, with
[101 checked counterexamples and 177 checked proofs](results/certificates-b31f656.csv).
Against 036f363 the two hardest groups gained 30 and 27 solves at 2.04×
and 1.69×. No model crossed the [regression threshold](results/recheck-b31f656-60.csv).
Among [18 slower models](results/recheck-all-b31f656-60.csv), six were
still slower by the median of three runs. Their excess time totaled
0.065 s. The largest was fib_23, from 0.030 to 0.056 s.

Problem19_label01 went from 43.45 to 14.98 s while p568 increased from
32.94 to 54.33 s. [Alternating p568 repeats](results/history-recheck-b31f656-60.csv)
used 00737e8 as base and b31f656 as new. Both solved it three times, with
medians of 41.22 and 24.70 s. The original slowdown did not repeat.
Disabling adaptive selection timed out three times.

## Alternating clock phases and generalization

With alternate-phase induction, 06bddf3 kept every b31f656 answer and
solved three more. cv32e40x p144 took 33.83 s and p256 took 27.44 s.
veer_axi p71 took 48.41 s. All [101 counterexamples and 180 safety
proofs](results/certificates-06bddf3.csv) passed, including all nine
Certifaiger obligations for p71. The Transition obligation alone took
888 s of separate checking. The two hardest groups gained 32 and 27
answers at 2.13× and 1.73×. There were [no flagged losses or
slowdowns](results/recheck-06bddf3-60.csv) against 036f363. Of the
[11 slower cases](results/recheck-all-06bddf3-60.csv), eight had higher
repeat medians, with a total excess of 0.070 s.

35104cf schedules clock elimination earlier for wide predecessor cones
and uses deeper concrete CTGs on fully initialized input-heavy circuits
with broad properties. It added p585, kept all earlier answers and took
37.93 s longer in total. The two hardest groups gained 33 and 27 answers
at 2.04× and 1.72×. All [282 witnesses](results/certificates-35104cf.csv)
passed. No [flagged regression](results/recheck-35104cf-60.csv) against
036f363 occurred. Among [14 slower cases](results/recheck-all-35104cf-60.csv)
seven had higher repeat medians, with 0.065 s total excess.

[Historical repeats](results/history-recheck-35104cf-60.csv) compare
06bddf3 with 35104cf on the four cases that grew by at least 20% and
5 s. The repeat medians for p256 were 30.39 and 34.23 s. Problem15_label58
went from 4.31 to 4.82 s. The losses on p144 and miter 82 did not repeat.

## Binary propagation and alternative paired search

7cbefc8 adds direct binary propagation and uses LinUCB with a different
binary conflict order on smaller paired searches. It solved p18 in 52.83 s,
but lost p144 and p71 relative to 35104cf. Total time increased by 256.48 s.
All [281 witnesses](results/certificates-7cbefc8.csv) passed. The two hardest
groups gained 32 and 27 answers against 036f363 at 1.95× and 1.65×.
The [flagged p428](results/recheck-7cbefc8-60.csv) went from 0.842 to
0.741 s on repetition. Among the [18 slower cases](results/recheck-all-7cbefc8-60.csv)
five had higher medians, with a total excess of 0.057 s.

In [three alternating repeats](results/history-recheck-7cbefc8-60.csv)
both 35104cf and 7cbefc8 solved p144 and p71 every time. Median times
increased slightly, from 23.19 to 23.92 s and from 22.90 to 23.21 s.
The timeouts did not reproduce. Disabling adaptive mode timed out in
all six runs. The paired runs establish a difference between these
two builds under this load, but do not isolate the binary watch change.

## State predicates specialized to one phase

6fb0d71 keeps all 7cbefc8 answers. It recovered p144 at 35.19 s and
veer_axi p71 at 38.05 s. p743 also finished at 39.59 s. Its proof matched
the previous untimed witness byte for byte, so the change in timing alone
does not show a new proof strategy on p743. In the two hardest groups the
candidate gained 34 and 27 answers over 036f363 at 2.30× and 1.74×.
[All 284 answers](results/certificates-6fb0d71.csv) were checked, including
101 counterexamples and 183 proofs. The p71 witness matched an independently
verified development build witness exactly.

No result crossed the [regression threshold](results/recheck-6fb0d71-60.csv).
In the [repeats of all 13 slower cases](results/recheck-all-6fb0d71-60.csv),
six median times increased. The positive differences totaled 0.069 s with
fib_23 the largest at 0.028 vs 0.055 s. The 46 timeouts cost 2760 s alone,
compared with the 1109.72 s total needed for 10×. The workspace tests
passed 249 cases with four ignored.

## Word equalities at control locations

3874d11 checks whether a union of regions distinguished by control position
and small data values forms an inductive invariant. Within each region a
partition of 32-bit words keeps track of equalities that survive merges.
On mem_slave_tlm.4 this produced a proof in 22.04 s. The other 284 models
solved by 6fb0d71 remained solved. [Witness checks](results/certificates-3874d11.csv)
covered 101 counterexamples and 184 proofs. Of the 106 models that took
official rIC3 more than a minute or remained unresolved, this run solved 62.
The paired baseline solved none of those 106 within 60 s.

Two cases met the regression threshold. [Three alternating trials](results/recheck-3874d11-60.csv)
reduced the gaps on bakery.3 and minepump_spec2_product21 to 0.132 and
0.033 s respectively. In a [separate repeat of all 21 slower cases](results/recheck-all-3874d11-60.csv)
nine median differences were positive, totaling 0.201 s. The largest was
minepump at 1.156 vs 1.282 s. Despite gaining one solve, this run cost
137.94 s more than the previous full run. Both baseline and candidate totals
grew, so the two aggregate measurements alone do not isolate the cost of
the word abstraction.

We separately [repeated the five cases](results/history-slower-3874d11-60.csv)
that took at least ten seconds longer than in the 6fb0d71 run. The base
column here denotes 6fb0d71. Both versions solved each case in every trial.
Two remained slower by median, cal188 (15.64 to 18.19 s) and cv32e40x p256
(29.58 to 38.22 s). The other three were faster, cal206 (23.17 to 19.83 s),
arbitrated_top_n4_w128_d128_e0 (17.25 to 14.56 s) and p568 (26.04 to
18.94 s). All five witnesses were byte-identical across versions.

## Evaluating state-only gates in batches

In c6a2655 a complete trace can be replayed 64 frames at a time. The next
state of the last lane is checked against the first state of the next batch.
2bd6b4b also evaluates state-only logic for up to 64 queued search nodes
together, before solving for the next input separately for each node.

For [three development trials](results/batch-development.csv) per case,
we pinned each model to one core and rotated binary order. v451 preceded
the word candidate selection refactor in 3874d11. v461 includes replay and
v462 includes both changes. These development builds used a different
compiler and no LTO. All emitted SAT. Median seconds were as follows.

| Model | v451 | v461 | v462 |
| --- | ---: | ---: | ---: |
| Problem11_label08 | 4.75 | 4.90 | 4.51 |
| Problem13_label23 | 19.42 | 18.36 | 6.93 |
| Problem15_label37 | 3.05 | 2.82 | 2.21 |

In the full release runs from 3874d11 to 2bd6b4b, the same three times
changed from 4.55 to 8.86, 12.45 to 11.64 and 3.12 to 2.19 s respectively.
[All 101 counterexamples and 180 proofs](results/certificates-2bd6b4b.csv)
were checked. No paired baseline solve was lost. [No regression](results/recheck-2bd6b4b-60.csv)
reached both 20% and 0.5 s. In [three repeats of all 11 slower cases](results/recheck-all-2bd6b4b-60.csv),
six median times were higher, with a combined positive difference of 0.066 s.
The workspace tests passed 253 cases with four ignored.

Relative to 3874d11, four previously solved models timed out. All four
produced byte-identical proofs outside the timing run. [Alternating
three-trial repeats](results/history-recheck-2bd6b4b-60.csv) comparing
3874d11 to 2bd6b4b solved every case on every trial for both versions.
Median times in seconds were 19.78 vs 17.24 for fastfir p10, 27.94 vs
27.27 for cv32e40x p144, 42.99 vs 36.22 for p743 and 46.74 vs 35.58 for
veer_axi p71. The four original timeouts still count as 240 seconds.

## Earlier clock search and generalization on wide pairs

9c4ad72 tries paired IC3 after reaching frame 12 and 256 generalizations
on the first concrete retry path. When simplifying a pair leaves more
independent inputs than in one original step, the inner search tries
a fixed CTG budget in place of the bandit. This recovered all four
previous timeouts and matched the set of 285 solved in 3874d11.
The extra p131 proof passed independent validation outside the deadline
and is excluded from the score. The [285 timed answers](results/certificates-9c4ad72.csv)
all passed witness checking. No model crossed the [regression
threshold](results/recheck-9c4ad72-60.csv). In the [repeats of all 19
slower cases](results/recheck-all-9c4ad72-60.csv) seven median times
increased, totaling 0.071 s. The largest increase was 0.027 s on fib_23.
Workspace tests passed 255 cases with four ignored.

## Counterexamples across clock pairs

df30dc6 tries a bounded search over 16 pairs on wide systems. It restores
both phases and checks every original transition and the final violation.
Certificate generation and checking started after the last timed model.
[All 101 traces and 185 proofs](results/certificates-df30dc6.csv) passed.
285 certificates matched previously validated files byte for byte.
[No paired slowdown](results/recheck-df30dc6-60.csv) exceeded both 20%
and 0.5 s. In [repeats of all 21 slower cases](results/recheck-all-df30dc6-60.csv),
nine median times were higher, with a combined positive difference of 0.071 s.

In the [three alternating repeats](results/clock-recheck-df30dc6-60.csv)
the base column denotes 9c4ad72 and new denotes df30dc6. The only additional
timed solve, cv32e40x p131, finished in all six repeats, with median times
of 19.10 and 20.78 s respectively. Both timed runs missed veer_axi p73.
The older binary timed out on all three repeats, while df30dc6 found a
31-step counterexample in 37.40, 31.58 and 30.38 s. The extra trace
passed validation outside the timed run. Its timeout remains in the total.
The df30dc6 library passed 100 tests. Its later workspace build included
the new compact and ordering tests, so the 259 workspace passes belong
to the next revision.

## Forward gate order and compact successor tables

3c5910f adds all constraint units and the target before emitting the
paired trace gates in forward frame order. It also evaluates compact
successor tables in batches of up to 64 state and input combinations.
All [102 traces and 184 proofs](results/certificates-3c5910f.csv) passed
checking, including 284 byte-identical matches with validated files.
Workspace tests passed 259 cases with four ignored.

Compared with df30dc6, veer_axi p73 crossed the deadline in the favorable
direction, while cv32e40x p743 went from 53.39 s to a timeout. In alternating
repeats, [p73](results/clock-recheck-3c5910f-60.csv) improved from 35.04 to
25.29 s and [p743](results/history-recheck-3c5910f-60.csv) from 21.82 to
21.73 s. All six default runs of p743 solved it. Its proof matched the
previous revision outside the deadline. With adaptive search off all three
runs timed out. The original timeout remains in the score.

[No slowdown](results/recheck-3c5910f-60.csv) crossed both thresholds.
Of [14 slower models](results/recheck-all-3c5910f-60.csv), seven remained
slower on median, totaling 0.046 s. In [five alternating trials against
036f363](results/compact-recheck-3c5910f-60.csv), fib_23 improved from
29.2 to 26.1 ms, fib_05 from 13.25 s to 65.5 ms and 77.c went from
27.2 to 27.3 ms. The first two use compact exploration. Preprocessing
already resolves the third.

9a8fdcf replaces a candidate occupancy counter with a sum of small
differences during an auxiliary IC3 search. The lifted clauses and the
equation for the entire original counter must pass initiation and
consecution. [All 101 traces and 187 proofs](results/certificates-9a8fdcf.csv)
passed checking, including 283 identical to previously checked files.
The official rIC3 group over 60 seconds or unsolved had 64 solves out
of 106, with a 1.98× speedup. The sample improved 13.64× and the other
204 models improved 2.81× relative to 036f363.

In [three alternating repeats](results/occupancy-recheck-9a8fdcf-60.csv)
against 3c5910f, a16-p32 and a16-p76 went from three timeouts each to
medians of 2.49 and 2.21 seconds. Building a second model up front also
caused [four reproducible slowdowns](results/recheck-9a8fdcf-60.csv)
against 036f363 on a16-p114, p38, p47 and p89. With adaptive search off
each median was below 0.20 seconds. Across [all 15 slower models](results/recheck-all-9a8fdcf-60.csv),
eight remained slower on median, totaling 7.677 seconds of positive
differences. The original run was 65.53 seconds slower than 3c5910f
despite solving two more models.

[cv32e40x p743](results/clock-recheck-9a8fdcf-60.csv) finished in
25.56 s after a timeout in 3c5910f. Its three-run medians were 23.92
and 21.94 s. [veer_axi p73](results/history-recheck-9a8fdcf-60.csv)
went from 29.22 s to a timeout. Both default configurations solved
all repeats with medians of 27.80 and 24.92 s. All three runs with
adaptive search disabled timed out. The later successful trace for
p73 is outside the timed result.

5c41f77 defers the occupancy search until at least 1024 literal deletion
attempts. It also tracks wide comparisons through conditional register
copies. [All 102 traces and 188 proofs](results/certificates-5c41f77.csv)
passed checking, including 287 byte-identical matches with validated files.
The sample, its complement and the 106 harder models improved 18.32×,
3.01× and 2.11× over 036f363. Of the latter group, 66 finished in time.
All 288 models solved by 9a8fdcf remained solved.

[Alternating trials against 9a8fdcf](results/occupancy-recheck-5c41f77-60.csv)
reproduced the new solve on a16-p13, from three timeouts to a 3.24 s
median. Medians on a16-p114, p38, p47 and p89 fell from 2.04–2.25 s to
0.16–0.19 s. Waiting for 1024 attempts cost time on p32 and p76, from
2.00 to 2.44 s and 2.21 to 3.70 s. The other new solve, [veer_axi p73](results/clock-recheck-5c41f77-60.csv),
finished in 34.80 s. Both versions solved every repeat, with medians
of 28.47 and 24.46 s.

[No slowdown](results/recheck-5c41f77-60.csv) against 036f363 met both
thresholds. [Repeating all 13 slower models](results/recheck-all-5c41f77-60.csv)
gave five slower medians, totaling 0.041 s. Excluding the fastest source
group, mann, leaves 2.70×. The 40 timeouts cost 2400 s, over twice the
1104.53 s budget for 10×.
The workspace suite passed 263 tests with four ignored.

### Learning a bounded difference between two words

212f7e1 samples comparisons of two data words and runs auxiliary IC3
on their difference. It rebuilds the full subtraction and checks the lifted
clauses on the original model. The [102 traces and 188 proofs](results/certificates-212f7e1.csv)
are byte-identical to those from 5c41f77. Both versions solved the same
290 models. This run cost 66.40 s more overall. Speedups over 036f363
were 17.33× on the sample, 2.96× on the other 204 models and 2.07× on
the hard group, where 66 of 106 finished in time. The 40 timeouts alone
cost 2400 s against the 1105.70 s target.

[Alternating runs with 5c41f77](results/offset-recheck-212f7e1-60.csv)
on Problem05_label49+token_ring.06 gave three timeouts on 5c41f77 and
51.27, 43.61 and 39.84 s on 212f7e1. Its separate proof matched the
one checked by Certifaiger. The initial 60 s timeout still counts.
On Problem05_label47+token_ring.13 the median rose from 6.89 to 7.53 s.
[No slower case](results/recheck-212f7e1-60.csv) against 036f363 met both
thresholds. [Repeating all 15](results/recheck-all-212f7e1-60.csv) gave
seven slower medians, totaling 0.046 s, with loopv3 the largest at 0.017 s.

72a41af tries word differences after the trace probes and splits the
induction step by all control codes. It matched the 290 solved models
and [all certificate hashes](results/certificates-72a41af.csv) of
212f7e1. Speedups were 17.17× on the sample, 2.89× outside it and
2.05× on the hard group (66 of 106 solved). The 40 timeouts cost
2400 s and the 290 solved models cost 1231.72 s. Both exceed the
1108.20 s budget for 10×.

[cal86](results/recheck-72a41af-60.csv) rose from 5.26 to 6.52 s,
then fell from 4.77 to 4.30 s on repeated medians against 036f363.
[Repeating all 15 slower models](results/recheck-all-72a41af-60.csv)
left 11 slower medians totaling 0.174 s of excess time, led by p133
at 0.118 s. [Against 212f7e1](results/offset-recheck-72a41af-60.csv),
Problem05_label49+token_ring.06 finished twice instead of once in
three trials, with the full run still charged 60 s. The median for
Problem05_label47+token_ring.13 rose from 8.21 to 13.14 s. This trace
finishes before the difference probe. [Six more alternating pairs](results/trace-recheck-72a41af-60.csv)
on that model gave medians of 4.96 s for both versions.

f9e636f builds a backward closure over control predicates, refines some
predecessors with unsatisfiable cores from data bits and restores omitted
word logic on demand. It also raises the internal limit of the difference
search from 25 to 42 s. The external limit remains 60 s. Two new solves
brought the total to 292. Speedups were 17.53× on the development sample,
2.98× on the other 204 models and 2.10× on the hard group (68 of 106).
The 38 timeouts cost 2280 s. Solved cases alone cost 1261.79 s against a
1110.47 s budget. [All 102 traces and 190 proofs](results/certificates-f9e636f.csv)
passed. Of the 290 retained witnesses, 288 were byte-identical. For both
versions of Problem15_label58 and the new Problem15_label46, eight
Certifaiger obligations were checked by SAT and the Transition miter was
reduced to zero using independently checked truth tables.

In the [alternating trials against 72a41af](results/closure-recheck-f9e636f-60.csv),
Problem15_label46 and Problem17_label44 went from three timeouts each to
three solves each, with medians of 31.01 and 34.30 s. Problem17_label44
remains a timeout in the full run. Its separately generated proof passed
the same nine checks. Problem05_label49+token_ring.06 finished in 55.84 s
in the full run, then timed out in one repeat. Its median dropped from
31.26 to 26.85 s. Problem15_label37 rose from 1.66 to 2.46 s and the 2024
Problem15_label58 rose from 4.75 to 5.50 s. [cal86](results/recheck-f9e636f-60.csv)
rose from 5.07 to 6.59 s against 036f363 but the median fell from 4.99
to 4.21 s. Of the [10 slower cases](results/recheck-all-f9e636f-60.csv)
against 036f363, seven had slower medians, totaling 0.041 s of excess.

[A separate four-model run](results/branch-recheck-f9e636f-60.csv)
repeated three pairs at lower concurrency. Problem13_label23 improved
from 4.51 to 3.43 s and Problem15_label37 from 1.41 to 1.18 s. Both
Problem15_label58 proofs got slower. The 2024 median rose from 3.86
to 4.34 s and the 2025 median from 4.39 to 4.79 s. The extra search
builds state samples even when two-step induction would have sufficed.

## Functional transitions with trailing control bits (10678a9)

The backward search now also handles a functional update with data words
followed by control bits. It drops the environment constraint during
predecessor checks and uses whole control rows without simulation hints.
For Problem15_label35 this proves safety in 27.32 s. Its transition check
simplified 275,887 local equalities and proved the residual output zero
using CaDiCaL. All [291 timed answers](results/certificates-10678a9.csv)
passed verification, including 102 traces and 189 proofs. Three more
proofs passed outside the timed run. The 39 timeouts cost 2340 s and
the solved cases cost 1276.69 s. The target for this pair is 1117.34 s.

The 126-model sample sped up 17.29× and the other 204 models sped up
2.93×. On the 106 hard cases the engine solved 67 and sped up 2.06×.
All 162 baseline solves were retained. Compared with f9e636f, the gain
on Problem15_label35 came with two timeouts on previously solved cases.

In [three paired trials](results/control-recheck-10678a9-60.csv) against
f9e636f, Problem15_label35 went from three timeouts to three solves with
a 16.65 s median. Problem17_label44 went from one solve to two.
Problem15_label46 rose from 28.99 to 31.86 s and
Problem05_label49+token_ring.06 fell from 38.57 to 29.69 s.
[Repeating the two lost cases](results/history-recheck-10678a9-60.csv)
also ran the candidate with adaptive search disabled. Both normal
configurations solved both cases three times. Both changes in median
reversed direction, to 31.90 → 29.54 s and 29.56 → 36.68 s respectively.
Disabling adaptive search led to six timeouts. Both original timeouts
remain charged in full.

Of the [17 cases slower than 036f363](results/recheck-all-10678a9-60.csv),
eight still had higher medians on repetition. The positive differences
totaled 0.396 s. A [separate repeat](results/recheck-10678a9-60.csv)
on qspiflash_dualflexpress_divfive-p133 measured 3.21 s for the baseline,
4.37 s for the candidate and 4.08 s with adaptive search disabled.

[Alternating the binaries on p133 and cal86 one case at a time](results/isolated-recheck-10678a9-60.csv)
gave 2.45 → 2.28 s on p133 and 4.07 → 3.75 s on cal86. The slowdown
on p133 did not persist across repeated runs at different concurrency.

## Reusing refutations between predecessor queries (4ebc070)

During case refinement the solver retains gate clauses and supplies
boundary values as assumptions. A failed subset gives a clause that
applies to subsequent targets. Each entry records its frame and local
gate number because the number of gates per frame changes. The cache
never retains a core conditioned on a simulation sample.

The full run kept all 167 baseline solves and all 291 from 10678a9.
The [102 counterexamples and 192 proofs](results/certificates-4ebc070.csv)
passed the audit. The 126-model sample sped up 17.16×, the other 204
models sped up 3.10×, and the 106 hard cases sped up 2.18× with 70
solves. Both timeouts (2160 s) and solved cases (1216.03 s) individually
exceed the target of 1100.45 s. The [13 slower cases](results/recheck-all-4ebc070-60.csv)
were all in the small sample. Six still had slower medians, totaling
0.034 s of excess. The largest was loopv3 at 0.015 s.

[Three alternating trials per case](results/control-recheck-4ebc070-60.csv)
against 10678a9 reproduced gains for Problem15_label46 (29.66 → 17.26 s),
Problem17_label44 (34.94 → 28.43 s) and Problem15_label35 (15.86 → 10.16 s).
The two Problem15_label58 medians fell from 4.66 to 4.19 s and from
5.00 to 4.07 s. Problem05_label49+token_ring.06 also returned to the
solved set at 32.46 s. Its difference proof does not use the new cache.

## Aligned queue addresses (71dc724)

[The full run](results/all-71dc724-60.csv) retained all 164 baseline solves.
The 126 development cases sped up by 18.23×, the other 204 by 3.02×, and
the 106 hard cases by 2.14× with 70 solved. The 36 timeouts cost 2160 s.
Solved cases took 1334.89 s, already more than the 1113.50 s target.
The [102 counterexamples and 192 proofs](results/certificates-71dc724.csv)
passed the audit. The xepic_a18-p1 proof passed all nine checks, including
an equivalence check for the transition relation.

The address projection represents the upper part of the difference
between two pointers by the number of occupied slots. It keeps the
low two bits of both pointers and checks the lifted invariant at full
width. Only xepic_a18-p1 matched the complete pattern. It took 18.67 s.
In [alternating trials against 4ebc070](results/address-recheck-71dc724-60.csv)
it went from three timeouts to a 12.12 s median. a16-p75 still timed out
in every trial. a16-p32 rose from 2.33 to 2.38 s.

Problem05_label49+token_ring.06 went from 32.46 s to timeout in the full
run. The two normal configurations solved it in all three
[paired repeats](results/history-recheck-71dc724-60.csv) with medians
of 23.13 and 24.90 s. Disabling adaptation gave three timeouts.
This model uses the difference proof, so the timing loss alone does
not establish a cost of the queue projection.

Of [15 cases slower than 036f363](results/recheck-all-71dc724-60.csv),
six had higher medians on repetition. Their positive differences summed
to 0.049 s, with loopv3 the largest at 0.019 s. The bakery.3 and cal86
medians fell from 2.16 to 2.03 s and from 4.24 to 3.93 s.

## Simulating through delayed input constraints (eb74706)

[The full run](results/all-eb74706-60.csv) retained all 165 baseline solves
and all 294 solves from 71dc724. The 126 development cases sped up by 17.16×,
the other 204 by 3.14×, and the 106 hard cases by 2.24× with 71 solved.
The 35 timeouts cost 2100 s, and the 295 solved cases cost 1240.62 s.
The 10× target allows 1106.71 s in total. The
[103 counterexamples and 192 proofs](results/certificates-eb74706.csv)
passed the audit.

A state constraint can make an input illegal one step after it is chosen.
Sampling the input again at that point cannot repair the path. The
simulator now evaluates small next-state cones for state-only constraints
and resamples rejected lanes before advancing. An extra check of the final
successor can miss terminal counterexamples. The search only proposes
traces, and the original system checks each step.

Ridecore took 3.97 s and produced a counterexample at depth 17.
In [three alternating repeats](results/delayed-recheck-eb74706-60.csv)
it went from three timeouts to a median of 3.89 s.
Problem05_label49+token_ring.06 timed out in both full runs.
The repeats all finished, with medians of 26.32 and 24.21 s.
Of [12 cases slower than the baseline](results/recheck-all-eb74706-60.csv),
seven retained higher medians and their positive differences summed to
0.037 s. [cal86](results/recheck-eb74706-60.csv) went from 4.71 versus 5.80 s
in the full run to 4.12 versus 3.80 s in the repeats.

### 9ff1cb2

[All 330 paired runs](results/all-9ff1cb2-60.csv) retained all 162 baseline
solves and all 295 solves from eb74706. The candidate solved 297 with
[103 checked traces and 194 proofs](results/certificates-9ff1cb2.csv).
296 witnesses matched previously verified files byte for byte.
The 126 development cases improved by 16.38× and the other 204 by 3.15×.
On the 106 hard cases the candidate solved 73 and achieved 2.25×.
The 33 timeouts alone cost 1980 s, and the solves cost 1367.51 s.
The combined budget at 10× would be 1113.02 s.

The interleaved action search proved pgm_protocol in 10.12 s. Its
[three paired repeats against eb74706](results/interleave-recheck-9ff1cb2-60.csv)
went from three timeouts to a median of 6.63 s. The independent checker
enumerated 7,125,121 live transitions. Problem05_label49+token_ring.06
finished in 53.96 s after timing out in the preceding full run.
It follows the difference projection path. Both versions solved all three
repeats with medians of 23.40 and 22.77 s.

Of [17 cases slower than 036f363](results/recheck-all-9ff1cb2-60.csv),
five retained higher medians, adding 0.045 s. The largest was loopv3
at 0.016 s. For [cal86 and p133](results/recheck-9ff1cb2-60.csv) the
full runs took 4.41 vs 5.51 s and 3.15 vs 4.01 s. The repeat medians
were 4.11 vs 3.75 s and 2.52 vs 2.30 s. The table keeps the original runs.

### 86c0edb

[The full run](results/all-86c0edb-60.csv) retained all 163 baseline
solves. Of 297 solves, [103 were counterexamples and 194 were safety
proofs](results/certificates-86c0edb.csv). A separate certificate run with
more time also verified Problem17_label44. Its timeout stays in the score.
The original sample improved by 17.06× and the 204 other cases by 3.05×.
The 106 hard cases improved by 2.20× with 73 solves. Timeouts cost 1980 s
and completed solves cost 1472.20 s. The 10× budget was 1111.14 s.

[Alternating with 9ff1cb2](results/ranked-recheck-86c0edb-60.csv),
a16-p75 went from three timeouts to a median of 13.82 s. Its full run
took 14.23 s. The other address proof, xepic_a18-p1, rose from 12.18
to 12.64 s in repeats. With the smaller interleaving search threshold,
bakery.3, brp2.3 and collision.1 went from 2.01, 4.12 and 0.60 s
to 0.14, 0.21 and 0.11 s. Allowing terminal errors in the auxiliary
projection changed the Problem05_label49+token_ring.06 median from
24.95 to 25.07 s. It took 57.80 s in the full run.

Problem17_label44 rose from 54.05 s to a timeout. During
[three repeats](results/history-recheck-86c0edb-60.csv), both versions
always solved it, but the median rose from 27.44 to 31.66 s. All three
runs with adaptive strategies disabled timed out. This model uses
backward closure over control predicates. Neither ranking slots nor
enumerating interleavings contributed to the search on this model.
In [other paired repeats](results/slow-recheck-86c0edb-60.csv),
p743 and example_95 each showed a gap under 0.1 s after full runs
differing by over 15 s. Ridecore_SLL retained a slowdown from 9.75
to 10.73 s.

Of [20 cases slower than 036f363](results/recheck-all-86c0edb-60.csv),
seven retained higher medians. The positive differences summed to 0.044 s.
The largest full-run baseline regression, p567, went from 11.92 versus
13.81 s to 10.94 versus 7.06 s in repeats.

### 8fe568a

Guarded induction solved xepic_a17-p0 in 53.17 s. The control cone
excludes all error positions except step 19 from reset. Incremental SAT
checks of the 32 output differences help discharge that step. The
[paired repeats](results/guarded-recheck-8fe568a-60.csv) against 86c0edb
gave a median of 47.63 s after three timeouts on the previous version.
On a16-p75 the median rose from 14.15 to 14.46 s. Problem17_label44
returned in 48.26 s via the existing control search.

All 164 baseline solves and all 297 previous solves were retained.
All [299 certificates](results/certificates-8fe568a.csv) passed checks.
Eight of the [14 slower baseline cases](results/recheck-all-8fe568a-60.csv)
remained slower at the median. Their positive differences summed to
0.055 s and the largest was 0.020 s. All were in the original sample.

### 385d7ca

The paired search dropped the parent-lemma ordering preference when the
original search exhausted its first internal-signal retry budget and the
input count did not increase. It retained the baseline's 164 solves and
lost five relative to 8fe568a. There were no gains over 8fe568a in the
timed run. All [294 certificates](results/certificates-385d7ca.csv) passed,
including 290 byte-identical matches to previously verified witnesses.
Six other certificates, including p151 and the five losses, passed under
the longer verification deadline. Their timed results remain timeouts.

[Paired repeats](results/parent-recheck-385d7ca-60.csv) show the variability
near the limit. The previous engine timed out on all three runs of p151.
This version timed out once and completed in 59.68 and 30.07 s. Median
times rose for p256 (24.38 to 34.71 s), p585 (8.33 to 11.56 s), p608
(9.87 to 10.61 s), and p567 (7.57 to 9.35 s). The last property returns a
concrete path before the changed ordering takes effect.

Ten of [14 slower cases](results/recheck-all-385d7ca-60.csv) had higher
medians than 036f363, with 0.083 s of positive differences in total.
The largest full-run regression was cal86 (4.41 to 5.34 s). The median
gap was 0.027 s on the retest of all slower cases, and a [separate
retest](results/recheck-385d7ca-60.csv) gave 4.49 to 4.13 s.

On [three alternating repeats of the five losses](results/history-recheck-385d7ca-60.csv),
the median times in seconds for 8fe568a and 385d7ca were 40.99 and 50.70
for xepic_a17-p0 (one timeout each), 27.89 and 35.42 for Problem05_label49
with token_ring (one timeout on 8fe568a), 25.73 and 26.07 for
Problem17_label44, 18.63 and 18.34 for p131, and 22.09 and 24.03 for
veer_axi-p73. Every adaptive-off repeat timed out. The two largest median
regressions occurred outside the changed paired-clock search.

### Adaptive search on and off in 385d7ca

[This diagnostic run](results/adaptive-385d7ca-60.csv) paired the same
executable with and without `--adaptive false`. It measures the combined
effect of the optional searches and strategy selection. Both sides include
the other engine changes since 036f363. With the same 60 s deadline, the
disabled configuration solved 173 in 10827.04 s and the default configuration
solved 300 in 3012.52 s (3.59×). The latter kept all 173 and solved 76 of
the 106 difficult cases. The [certificate audit](results/adaptive-certificates-385d7ca.csv)
covers 103 SAT and 197 UNSAT results including the six additional solves
relative to the 385d7ca run against 036f363. For example, xepic_a17-p0
finished in 59.62 s this time. The earlier timeout still stands.

All [22 slower cases](results/adaptive-recheck-385d7ca-60.csv) were
from the easiest group. On three alternating repeats, 18 had higher
medians with adaptive search. The positive differences summed to 0.316 s.
The largest was 2.46 to 2.62 s on qspiflash_dualflexpress_divfive-p133.

### Overlapping projections in be8d97c

The [330 paired timings](results/all-be8d97c-60.csv) gave 3.34× overall,
16.04× on the original sample and 3.17× on the other 204 cases. Of the
106 difficult cases 76 finished, with a 2.27× speedup on that group.
All [104 SAT and 196 UNSAT certificates](results/certificates-be8d97c.csv)
passed. All 293 common results with 385d7ca had identical certificate hashes.

Of the seven gains since 385d7ca, six also finished in the earlier
adaptive comparison. The [level 16 witness](witnesses/README.md#level-16)
is new. Its first run took 3.87 s and the [paired repeats](results/projection-recheck-be8d97c-60.csv)
went from three timeouts to a 3.18 s median. For levels 5 and 73 the
medians changed from 0.505 to 0.522 s and from 3.316 to 3.271 s.

The one loss, dspfilters_fastfir_second-p10, went from 32.97 s to a
timeout. [Alternating repeats](results/history-recheck-be8d97c-60.csv)
finished all three times on both versions, with medians of 15.722
and 15.729 s. The longer certification run produced the same proof as
385d7ca. With adaptive search disabled, all three repeats timed out.

On [repeating the 19 slower cases](results/recheck-all-be8d97c-60.csv),
nine had a higher median than 036f363, totalling 0.049 s of positive
differences. The largest original slowdown was qspiflash_dualflexpress_divfive-p133,
from 3.20 to 4.05 s. A [separate repeat](results/recheck-be8d97c-60.csv)
gave 2.52 and 2.39 s.

### Restricting the change in literal order in f6c1a4d

The [full comparison](results/all-f6c1a4d-60.csv) gave 3.56× overall,
17.30× on the original sample, 3.37× on the other 204 cases and 2.43×
on the 106 hardest cases, with 76 of those solved. The [certificate
audit](results/certificates-f6c1a4d.csv) verified 104 counterexamples
and 196 proofs. The 30 timeouts cost 1800 s and the other cases took
1310.24 s. The target total is 1106.23 s.

Among 299 common solves with be8d97c only p256, p585 and p608 changed
certificate hashes. Together these three account for 4.85 s of the 221.27 s
difference in candidate totals. [Paired medians](results/parent-recheck-f6c1a4d-60.csv)
went from 14.34 to 16.21 s, 11.68 to 7.87 s and 10.57 to 9.17 s,
respectively. The p151 median rose from 30.56 to 31.19 s and p567 rose
from 6.85 to 7.87 s. Attributing the aggregate difference to literal
order would overstate the evidence.

The new loss was xepic_a17-p0, from 55.22 s to timeout. [Repeats](results/history-recheck-f6c1a4d-60.csv)
finished on both versions in every trial, with medians of 33.79 and 40.13 s.
All three adaptive-off repeats timed out. The separate proof check passed.
Fastfir p10 returned at 24.27 s. [Five other repeats](results/slow-recheck-f6c1a4d-60.csv)
showed changes from 16.69 to 15.80 s for p18, 12.88 to 12.98 s for p568,
18.77 to 17.51 s for Problem15_label46, 11.21 to 14.82 s for fastfir p45
and 10.02 to 11.81 s for Ridecore SLL.

Five of [21 cases slower than 036f363](results/recheck-all-f6c1a4d-60.csv)
retained a higher median. Positive differences totalled 0.040 s. In [separate
repeats](results/recheck-f6c1a4d-60.csv), cal86 went from 4.16 to 3.85 s and
qspiflash_dualflexpress_divfive-p133 went from 2.52 to 2.35 s.

### Two sets of projected distances in 25ee8fd

For larger populations, estimate costs from the goal during a short forward
search. Pick a visited state with many available moves, build a new set of
distance tables from that state and search backwards. The final path may
meet any compatible state in the forward search.

The [full run](results/all-25ee8fd-60.csv) retained all 164 baseline solves
and all 300 solves from f6c1a4d. It achieved 18.18× on the development set,
3.41× outside it, and 2.44× on the 106 hard models with 78 solved. All
[105 counterexamples and 197 proofs](results/certificates-25ee8fd.csv)
passed validation. Every certificate shared with f6c1a4d had the same hash.
The 28 timeouts cost 1680 s and the 302 solves cost 1390.33 s. Each part
exceeds the 1104.00 s budget.

The new counterexample on level_10 took 11.89 s. In [alternating runs](results/projection-recheck-25ee8fd-60.csv)
it went from three timeouts to a median of 10.11 s. The medians for levels
16, 5 and 73 moved from 3.177 to 3.273 s, 0.510 to 0.509 s and 3.266 to
3.273 s respectively. The other gain, xepic_a17-p0, took 46.21 s and
uses a different proof method. Both revisions solved it on all three
[repeats](results/slow-recheck-25ee8fd-60.csv) in 36.27 and 36.54 s
respectively by median. The same file covers all four cases at least 10 s
slower than f6c1a4d. The median changes were 20.96 to 20.97 s for p131,
24.40 to 24.75 s for p144, 27.20 to 26.92 s for Problem17_label44 and
14.52 to 14.60 s for example_95.

Of [18 cases slower than 036f363](results/recheck-all-25ee8fd-60.csv),
eight retained a higher median, with positive differences totalling 0.045 s.
In [separate repeats](results/recheck-25ee8fd-60.csv), cal86 improved
from 4.155 to 3.753 s and p133 from 2.502 to 2.323 s.

### Splitting the transfer graph in 5372159

When one edge separates a dense target from a group of initially set bits,
try two independent schedules. A breadth-first search tracks both schedule
positions and the original control state to find a legal interleaving.
The resulting [level_48 witness](witnesses/README.md#level-48) took 2.28 s
in the [full comparison](results/all-5372159-60.csv). Its [alternating
repeats](results/bridge-recheck-5372159-60.csv) went from three timeouts to
a median of 2.02 s. Level 16 slowed from 3.447 to 4.096 s, level 10 from
10.537 to 10.640 s and level 5 from 0.498 to 0.504 s. Level 73 improved
from 3.471 to 3.362 s.

Overall speedup dropped to 3.43×. The development set reached 18.91×,
the remaining 204 models 3.24× and the 106 hard models 2.35× with 75 solved.
The 31 timeouts cost 1860 s and the 299 solves cost 1383.25 s against a
combined target of 1113.07 s. All [106 SAT and 193 UNSAT certificates](results/certificates-5372159.csv)
passed checks. Every one of the 298 shared solves had the same certificate
hash as in 25ee8fd. All 163 baseline solves were retained. Of [11 slower
cases](results/recheck-all-5372159-60.csv), five retained a higher median,
with positive differences totalling 0.051 s.

[Five other models](results/slow-recheck-5372159-60.csv) slowed by at
least 10 s compared with 25ee8fd on the first run. Median times changed
from 23.66 to 25.62 s for veer_axi p71, 25.44 to 26.00 s for p73,
11.46 to 11.38 s for fastfir p45, 15.24 to 15.12 s for cv32e40x p256
and 7.68 to 7.88 s for p472.

[All four timeout regressions](results/history-recheck-5372159-60.csv)
recovered on each of three alternating repeats for both versions. The
medians changed from 35.31 to 35.63 s on xepic_a17-p0, 24.35 to 24.31 s
on Problem05_label49+token_ring.06, 27.01 to 25.97 s on Problem17_label44,
and 27.17 to 27.57 s on p151. With adaptive search disabled, all twelve
runs timed out. The additional proofs passed checks. The first runs are
still charged 60 s each.

### Finding a meeting point before the crossing in 98dd741

When every set bit must cross the cut, the solver can explore a short
forward prefix and pick a state with space to move. In the [full run](results/all-98dd741-60.csv),
[level 27](witnesses/README.md#level-27) took 4.44 s. In [three repeats](results/bridge-recheck-98dd741-60.csv)
it went from three timeouts to a median of 3.343 s. Times for levels 10
and 16 fell from 11.486 to 10.836 s and 3.822 to 3.559 s. Times for
levels 48, 5 and 73 rose from 2.143 to 2.229 s, 0.541 to 0.548 s and
3.396 to 3.557 s.

The development set reached 17.45×, the other 204 models 3.16× and the
106 hard models 2.29× with 75 solved. The 31 timeouts cost 1860 s. The
299 solves cost 1499.46 s against a combined target of 1121.51 s. All
[106 SAT and 193 UNSAT certificates](results/certificates-98dd741.csv)
passed checks and all 298 solves shared with 5372159 had identical
certificate hashes. All 163 baseline solves were retained. Of the
[17 models slower than the baseline](results/recheck-all-98dd741-60.csv),
seven still had a higher median, with positive differences totalling
0.139 s and a maximum of 0.083 s on qflexpress_divfive p39. The
[separate p567 comparison](results/recheck-98dd741-60.csv) went from
13.50 to 8.21 s.

Compared with 5372159, veer_axi p73 went from 47.01 s to a timeout.
[Both versions solved it on all three repeats](results/history-recheck-98dd741-60.csv),
but median time rose from 26.09 to 29.16 s. All three runs with adaptive
search disabled timed out. In [additional repeats](results/slow-recheck-98dd741-60.csv)
the two versions solved all four cases that had also timed out in
5372159 after being solved in 25ee8fd. Median times changed from 43.71 to
42.19 s on xepic_a17-p0, 28.86 to 25.65 s on Problem05_label49+token_ring.06,
30.82 to 31.30 s on Problem17_label44 and 30.54 to 29.86 s on p151.
The three other large timing swings reduced to median increases of
0.03 s on p144, 0.23 s on Problem14_label52 and 0.34 s on Problem14_label54.
The five extra certificates passed checks. All five timeouts remain charged.

### Clearing a blocked route in a592099

When the receiving side has ample space but the route to the bridge
is blocked, a 0–1 breadth-first search counts the obstructed steps.
This guides the search for a legal transfer schedule. The new
[level 66 witness](witnesses/README.md#level-66) took 4.78 s in the
[full run](results/all-a592099-60.csv). In [alternating repeats](results/bridge-recheck-a592099-60.csv)
the median went from a timeout to 4.284 s. Times increased for levels
10 (11.602 to 12.582 s), 16 (3.704 to 3.723 s) and 48 (2.266 to 2.690 s).
They fell for levels 5 (0.565 to 0.540 s), 27 (4.085 to 3.771 s)
and 73 (5.125 to 3.958 s).

Overall speedup reached 3.84×, with 18.00× on the original 126 models,
3.65× on the other 204 and 2.65× on the 106 hard models (80 solved).
All 166 baseline solves and all 299 previous solves were retained.
The 26 timeouts cost 1560 s. Solved models took 1312.99 s, already above
the target of 1104.54 s. All [108 SAT and 196 UNSAT certificates](results/certificates-a592099.csv)
passed checks. All 299 certificates for shared solves matched 98dd741
byte for byte. Of [14 slower cases relative to the baseline](results/recheck-all-a592099-60.csv)
eight retained a higher median, adding 0.111 s in total. The largest
increase was 0.072 s on dblclockfft_butterfly_ck1 p428.

[Five additional comparisons](results/slow-recheck-a592099-60.csv)
ran alongside certificate checks, builds and other diagnostics. Four
models solved after a timeout in 98dd741 also solved with the old binary
on all three repeats. Median times changed from 47.40 to 29.52 s for
Problem05_label49+token_ring.06, 38.56 to 41.84 s for Problem17_label44,
38.11 to 42.68 s for p151 and 34.15 to 50.19 s for veer_axi p73.
The last had one new timeout. Both full runs timed out on xepic_a17-p0.
In repeats it went from one timeout to two, raising the median from
46.12 to 60 s. Its separately generated proof passed verification.
These four recovered solves cannot be attributed to the route search.

### Assumption-free SAT calls in 63725ca

The full comparison kept all 168 baseline solves. The candidate solved
the same 304 models as a592099. [All 108 counterexamples and 196 proofs](results/certificates-63725ca.csv)
passed verification and matched the previous certificate hashes. The
speedup was 17.15× on the initial 126 models, 3.72× on the remaining 204,
and 2.69× on the 106 harder models (80 solved). The solved models alone
used 1252.40 s, above the 1100.56 s target, plus 1560 s for 26 timeouts.
The correctness fix is independent of timing variation across runs.

Of [20 models slower than 036f363](results/recheck-all-63725ca-60.csv),
seven remained slower by median time, adding 0.053 s in total. In a
[separate comparison to a592099](results/slow-recheck-63725ca-60.csv)
fastfir p10 rose from 26.96 to 28.58 s on the median of three repeats.
[Seven transfer search models](results/bridge-recheck-63725ca-60.csv)
finished in both versions on every repeat. The largest increase was
0.21 s for level_73.

The [180 s diagnostic](results/extended-63725ca-180.csv) covered all
26 candidate timeouts. Each binary ran once per model, with up to
15 models in parallel during builds, certificate checks and other
diagnostics. Only the candidate solved xepic_a17-p0 (UNSAT, 81.62 s).
Its additional proof passed verification. Both timed out on the other
25. The figures in the table use the original 60 s runs exclusively.

### Follow-up on the five variable timings in a592099

In [three further alternating trials](results/pinned-recheck-a592099-60.csv),
each model ran on a fixed logical CPU (8, 10, 12, 14 and 16 in table
order). The five pairs ran concurrently, with the main benchmark queue
paused. Both 98dd741 and a592099 solved every trial.

| Model | 98dd741 median (s) | a592099 median (s) |
| --- | ---: | ---: |
| xepic_a17-p0 | 37.34 | 36.58 |
| Problem05_label49+token_ring.06 | 23.55 | 23.59 |
| Problem17_label44 | 27.65 | 27.24 |
| cv32e40x p151 | 29.89 | 29.21 |
| veer_axi p73 | 25.29 | 25.07 |

The large increases seen under mixed load did not recur. These trials
cannot isolate CPU affinity from changes in concurrent load. They leave
the original 330-model results unchanged.

### Removing the activation literal in 9d66d5b

The propagation cursor correction retained all 164 baseline solves.
The speedup was 17.32× on the original 126 cases, 3.28× on the other
204, and 2.39× on the difficult group (76/106). The candidate spent
1423.13 s on solved models and 1800 s on 30 timeouts. All [108 SAT and
192 UNSAT certificates](results/certificates-9d66d5b.csv) passed and
matched the corresponding hashes from 63725ca. Five proofs generated
outside the timed run also passed.

For [14 models slower than 036f363](results/recheck-all-9d66d5b-60.csv)
five retained a higher median. The increases summed to 0.046 s. The
[seven transfer cases](results/bridge-recheck-9d66d5b-60.csv) finished in
all repeats, with the largest increase on level_73 (4.22 to 4.69 s).

[Four timeouts relative to 63725ca](results/history-recheck-9d66d5b-60.csv)
all solved on every repeat with both default binaries. In order, the
medians changed from 24.51 to 28.63 s on Problem05_label49+token_ring.06,
42.00 to 27.70 s on Problem17_label44, 27.66 to 26.45 s on p151 and
20.35 to 20.34 s on p743. Disabling adaptive search in 9d66d5b timed out
on all twelve repeats. These measurements ran alongside builds and other
diagnostics. They do not replace the four timeouts.

### Contiguous watch storage in 617e35c

The full run retained all 162 baseline solves. It took 3223.99 s overall,
including 1800 s for 30 timeouts. The gain was 16.90× on the original
sample, 3.32× outside it and 2.43× on the difficult group (76/106).
The 9d66d5b candidate took 3223.13 s in its run. The small change in
the baseline-relative ratio reflects a slower baseline in this run.
An earlier six-model developer comparison suggested a 7% speedup, which
the full comparison did not reproduce.

[All 108 SAT and 192 UNSAT certificates](results/certificates-617e35c.csv)
passed validation. The hashes matched for all 299 models solved in common
with 9d66d5b. Five additional proofs also passed. xepic_a17-p0 finished
in 42.88 s, while cv32e40x p144 rose from 51.64 s to a timeout. On
[three further trials](results/history-recheck-617e35c-60.csv) both
default binaries solved p144 every time, with medians of 24.15 and
23.23 s. The adaptive-off configuration timed out each time.

Of [14 cases slower than 036f363](results/recheck-all-617e35c-60.csv)
five retained a higher median, with increases totaling 0.030 s. The
largest median increase on the [seven transfer cases](results/bridge-recheck-617e35c-60.csv)
was 0.16 s on level_10 relative to 9d66d5b.

### Timing sensitivity of 9d66d5b

I repeated 12 cases with large timing changes or changes in timeout
status between 63725ca and 9d66d5b. Each case ran on a fixed CPU, with
12 cases in parallel. The [first set](results/pinned-recheck-9d66d5b-60.csv)
alternated the order of the binaries across three pairs. The
[second set](results/reverse-recheck-9d66d5b-60.csv) reversed that order.
All 144 runs finished within 60 seconds. The first set alone suggested
a 4.2% slowdown by sum of medians. Across six runs per case and binary,
the sum of medians went from 297.88 to 295.43 seconds and the sum of
means from 299.52 to 294.51 seconds. Three medians increased, most on
ILA_Piccolo_LUI_sanity (13.83 to 14.85 seconds). These diagnostics do
not replace the four timeouts at the original higher concurrency.

### VSIDS heap updates in dbaacf9

The [full comparison](results/all-dbaacf9-60.csv) retained the 159
baseline solves and added 141. Total time fell from 11365.25 to
3225.83 seconds (3.52×). Speedups were 18.63× on the 126 original
cases, 3.33× outside that set and 2.41× on the 106 hard cases (76
solves). The [108 counterexamples and 192 proofs](results/certificates-dbaacf9.csv)
passed validation. All 299 certificates shared with 617e35c had the
same hashes. Five additional witnesses also passed validation.

p144 finished in 28.17 seconds while xepic_a17-p0 timed out.
[Three diagnostic trials](results/history-recheck-dbaacf9-60.csv)
solved the latter with both 617e35c and dbaacf9, with medians of
38.95 and 36.25 seconds. Disabling adaptive search timed out each time.
Of [11 cases slower than the baseline](results/recheck-all-dbaacf9-60.csv),
nine remained slower by median with a total increase of 0.043 seconds.
The largest increase among the [seven transfer cases](results/bridge-recheck-dbaacf9-60.csv)
was 0.25 seconds on level_10 relative to 617e35c. The heap change did
not produce a clear improvement in overall runtime.

### Guarded arithmetic in c5ede1d

The [330 paired trials](results/all-c5ede1d-60.csv) retained all 167
baseline solves and added 138. The candidate spent 139.71 seconds on
the common cases, 1161.30 on gains and 1500 on 25 timeouts. Total time
fell from 11047.70 to 2801.01 seconds (3.94×). Speedups were 18.34×
on the original sample, 3.75× on the other 204 models and 2.70× on the
106 hard cases (81 solved). The 10× budget was 1104.77 seconds.
[108 counterexamples and 197 proofs](results/certificates-c5ede1d.csv)
passed validation, as did one additional proof. All 300 certificate
hashes from dbaacf9 were preserved.

fermat1-ll completed in 2.43 seconds. The [stored witness and controls](witnesses/README.md#guarded-word-equalities)
cover the original, three equivalent reorderings and three corrupted
updates. The four other gains over dbaacf9 were recoveries of earlier
solves. Seven of [13 slower cases](results/recheck-all-c5ede1d-60.csv)
remained slower by median, with increases totaling 0.044 seconds.

Two models took at least ten seconds longer than in dbaacf9. In
[three additional pairs](results/slow-recheck-c5ede1d-60.csv), p144
went from 25.83 to 26.40 seconds and veer_axi p73 from 33.27 to 30.08.
Relative to 63725ca, [another two such cases](results/peak-recheck-c5ede1d-60.csv)
went from 31.59 to 32.48 seconds on Problem17_label44 and from 16.51 to
17.28 seconds on miter 95. These repeats pinned each pair to a CPU and
overlapped other diagnostics. The largest median increase across the
[seven transfer cases](results/bridge-recheck-c5ede1d-60.csv) was 0.08
seconds on level_27. Original full-run timings remain unchanged.

### Composing loop invariants in 3b60a77

The [full comparison](results/all-3b60a77-60.csv) retained all 163
baseline solves and added 140. Time fell from 11158.65 to 3030.08
seconds (3.68×). The 27 timeouts cost 1620 seconds, exceeding the
1115.86 second total budget for 10×. Speedups were 18.48× on the
original 126, 3.49× on the other 204 and 2.54× on the 106 hard cases
(79 solved). All [107 counterexamples and 196 proofs](results/certificates-3b60a77.csv)
passed validation. The 302 results shared with c5ede1d had identical
certificate hashes. Four more certificates passed with extra time.
The new solve took 22.78 seconds. The [composition controls](witnesses/README.md#two-loops-with-distinct-invariants)
exercise a data permutation and two cross-branch faults.

Of [15 slower cases](results/recheck-all-3b60a77-60.csv), nine remained
slower by median, totaling 0.089 seconds extra. The largest median
increase in the [seven transfer tests](results/bridge-recheck-3b60a77-60.csv)
against c5ede1d was 0.40 seconds on level_10.

Three solves from c5ede1d timed out here. [Three repeat trials](results/history-recheck-3b60a77-60.csv)
recovered all three with both releases. Problem05 went from 22.75 to
24.79 seconds, p151 from 27.81 to 26.65 and veer_axi p73 from 23.73 to
23.71. All nine attempts with adaptive search disabled timed out.
[CPU-pinned pairs](results/slow-recheck-3b60a77-60.csv) covered all
nine increases of at least ten seconds relative to c5ede1d. Seven
seconds of additional median time on cv32e40x p18 did not persist
in [lower-concurrency repeats](results/p18-recheck-3b60a77-80.csv)
with an 80 second external limit and solver statistics enabled.
Both releases performed 1154 generalizations and verified 413 lemmas
on each run. [Repeats against dbaacf9](results/peak-recheck-3b60a77-60.csv)
still show an increase on p73 from 26.11 to 34.07 seconds. Repeat
trials are diagnostic only.

### Specializing the induction query in 68585e1

The [full comparison](results/all-68585e1-60.csv) kept all 165 baseline
solves and added 141. Aggregate time fell from 11034.35 to 2777.58 seconds
(3.97×). The original sample improved 18.03×, the 204 other cases 3.77×,
and the 106 hard cases 2.74× (82 solved). Solved cases took 1337.58
seconds and 24 timeouts added 1440 seconds. Each exceeds the 1103.44
second total budget for 10×. The [108 counterexamples and 198 proofs](results/certificates-68585e1.csv)
passed validation, as did a separate xepic_a17-p0 proof after the
deadline. All 303 timed certificates shared with 3b60a77 had the same
hashes. The only change among 305 shared with c5ede1d was Problem05.

Three models that timed out in 3b60a77 finished here. Only Problem05
used the new query. Its [three paired repeats](results/offset-recheck-68585e1-60.csv)
pinned to one CPU improved from 24.20 to 23.00 seconds by median.
The new proof added six unused gates for auxiliary queries. It passed
both the standard checker and all nine obligations with the structural
transition checker. The two recoveries on p151 and veer_axi p73 did
not use this optimization.

Five of [14 slower cases](results/recheck-all-68585e1-60.csv) remained
slower than 036f363 by median with increases totaling 0.022 seconds.
No case took ten seconds more than in 3b60a77. Two did relative to
c5ede1d. In [pinned repeats](results/peak-recheck-68585e1-60.csv),
cv32e40x p18 went from 14.21 to 14.70 seconds, veer_axi p71 from
23.64 to 24.78. The largest median increase among the [seven transfer
cases](results/bridge-recheck-68585e1-60.csv) was 0.29 seconds on level_16
relative to 3b60a77.

### Temporary transfers in 467af30

The [paired run](results/all-467af30-60.csv) solved 306 of 330, keeping
all 164 solved by 036f363. With 60 seconds charged per timeout, the
aggregate fell from 11,071.94 to 2,705.15 seconds (4.09×). The initial
126 models improved 19.53×, the other 204 improved 3.89×. On the 106
hard cases the candidate solved 82 and improved 2.80×. The 10× budget
was 1,107.19 seconds. The 24 timeouts cost 1,440 seconds and the other
306 cases took 1,265.15 seconds.

The [audit](results/certificates-467af30.csv) covers 109 counterexamples
and 197 proofs. It includes 303 identical copies of previously verified
witnesses. Of 305 solves shared with 68585e1, the only changed hash was
Problem05 after removal of six auxiliary gates. Two proofs obtained
outside the deadline, Problem17_label44 and xepic_a17-p0, passed
validation separately. Their original rows still cost 60 seconds each.

The new [level 20 trace](witnesses/README.md#level-20) took 4.43 seconds
in the full run. [Three pairs on a fixed CPU](results/return-recheck-467af30-60.csv)
gave three timeouts on 68585e1 and 3.90, 4.13 and 3.79 seconds here.
The search temporarily transfers four set bits out of the destination,
then sends 17 in. It combines consecutive moves of one bit, checks small
groups against a reverse reachability table, and synchronizes both
schedules before recovering the concrete trace.

Problem17_label44 went from 59.95 seconds to a timeout. In
[alternating repeats](results/history-recheck-467af30-60.csv) both
versions solved all three, with medians of 26.55 and 26.24 seconds.
All three runs with adaptive search off timed out. Seven of the
[12 slower models](results/recheck-all-467af30-60.csv) still had
higher medians than 036f363, totaling 0.086 seconds extra.

Two models took over ten seconds more than in 68585e1. In
[CPU-pinned repeats](results/slow-recheck-467af30-60.csv) p151 went
from 41.83 to 26.71 seconds and p743 from 20.53 to 20.27 seconds.
There was substantial trial variation. [Repeats against c5ede1d](results/peak-recheck-467af30-60.csv)
gave 27.14 to 26.79 and 21.37 to 20.53 seconds respectively. All
[seven earlier transfer cases](results/bridge-recheck-467af30-60.csv)
remained solved. Median time rose from 10.31 to 11.67 seconds for
level_10 and from 5.10 to 5.56 seconds for level_16.

### Reverse search and indexed unit propagation in 45f75bd

[All 330 pairs](results/all-45f75bd-60.csv) used 036f363 as the baseline,
one single-threaded IC3 run per binary and model, up to 32 models in
parallel, and a 60 s external deadline. The baseline solved 168 and the
candidate solved 307, including all 168. Total time fell from 11,004.01
to 2,692.29 s (4.09×). The initial 126 improved 18.23×, the other 204
improved 3.89×. The candidate solved 83 of the 106 difficult cases with a
2.83× improvement. The 23 timeouts alone cost 1,380 s, above the
1,100.40 s budget. The 307 solves took another 1,312.29 s.

[Certificate records](results/certificates-45f75bd.csv) cover 110
counterexamples and 197 proofs. Regeneration and verification ran after
timing. Of the 307 certificates, 304 matched a previously verified file
byte for byte. Every one of the 305 solved in both this run and 467af30
had an unchanged hash. Two additional proofs for xepic_a17-p0 and
cv32e40x-p151 passed validation outside the time limit.

The [level 90 witness](witnesses/README.md#level-90) took 13.30 s in
the full run. [Three pairs on one CPU](results/single-recheck-45f75bd-60.csv)
gave three timeouts on 467af30 and 17.52, 17.75 and 11.29 s on 45f75bd.
The search moves one set bit repeatedly while keeping the others fixed,
first in reverse and then toward a configuration reached in reverse.
It restores all intermediate transitions. [All eight other transfer
cases](results/bridge-recheck-45f75bd-60.csv) still solved in three trials
each. Level 10 took 14.28 to 14.99 s by median.

The other change builds occurrence lists for the residual clauses of
a guard query before projecting out variables. It starts each branch
with fresh assignments. On [two fixed-CPU comparisons](results/units-recheck-45f75bd-60.csv)
Problem15_label46 went from 39.83 to 29.52 s by median and Problem17_label44
from 40.55 to 39.92 s. The latter timed out once on 467af30, and in the
full run went from a timeout to 45.70 s.

Of [16 slower cases against 036f363](results/recheck-all-45f75bd-60.csv),
11 still had higher medians after three repeats. Their positive
differences totaled 0.254 s, including 0.127 s on butterfly_ck2_r0-p229.
All 16 are in the fastest official group.

The following comparisons use 467af30 as the reference. Concurrent
compilation, certificate checks and experiments affected repeat times.
The only lost solve was cv32e40x-p151, from 54.65 s to a timeout. In
[three repeats with an additional disabled configuration](results/history-recheck-45f75bd-60.csv)
both default builds solved all three, with medians of 36.18 and 35.33 s.
All three with adaptive search disabled timed out. In
[fixed-CPU pairs for increases of 5 to 10 s](results/medium-recheck-45f75bd-60.csv)
the same model timed out once on the earlier version and twice here.
The medians for fastfir_second-p45 increased from 26.58 to 27.99 s and
Problem05_label49+token_ring.06 from 38.13 to 41.12 s. For
[increases of at least 10 s](results/slow-recheck-45f75bd-60.csv) veer_axi-p71
went from 33.46 to 37.89 s, miter 95 from 27.60 to 34.48 s and
Problem14_label52 from 24.08 to 20.63 s. [Repeats against 68585e1](results/peak-recheck-45f75bd-60.csv)
also showed higher medians for p151 and miter 95.

The [180 s diagnostic](results/extended-45f75bd-180.csv) reran exactly
the 23 candidate timeouts against 036f363. There was one alternating
pair per model and up to 23 models in flight. This overlapped other
development runs. The baseline timed out on all 23. The candidate
proved p151 in 42.92 s and xepic_a17-p0 in 127.28 s. Neither result
changes the 60 s comparison. The other 21 timed out in both runs.

A [second fixed-CPU comparison](results/quiet-recheck-45f75bd-60.csv)
paused our other CPU-intensive runs. An unrelated build started on
the shared host partway through. All 42 runs finished within the deadline.
The medians for p151 rose from 37.35 to 41.19 s and veer_axi-p71 from
33.54 to 36.11 s. The other five medians fell. In particular, miter 95
went from 20.63 to 17.23 s, reversing the earlier direction. The clock
and miter searches were unchanged between these versions.

### Paired clock experiments before 3e53910

[Eight exploratory cases](results/clock-experiments-45f75bd-82.csv)
used development builds without LTO. Each model ran on a fixed CPU.
The three variants rotated in order across three trials with an 82 s
diagnostic timeout. Other jobs were active. The default used the clock
policy from 45f75bd. The early variant allowed a paired retry from
level 10 after 256 generalizations for fewer than 1,024 inputs. It
improved the median on p256 from 24.20 to 12.68 s, but on p151 it
selected a different literal order and timed out all three times.
The default solved p151 in 41.10, 45.81 and 43.95 s. The branchless
variant used a non-short-circuit Boolean OR for the two blocker tests
during SAT propagation. Its medians improved on p131 but increased
on p144, p151 and p743. Neither experimental variant was adopted.

3e53910 allows the earlier retry after 512 generalizations at the start
of a frame before deletion attempts. It also recovers both original
steps of a counterexample found by the paired IC3 search. The first
violation in [the checked p567 trace](witnesses/README.md#cv32e40x-p567)
is at step 13.

### Paired IC3 and replay in 3e53910

The [first run](results/all-3e53910-60.csv) used the same 330 models,
32 jobs and 60 s external deadline as 45f75bd. The baseline solved 156
and the candidate solved 300, including all 156. Time fell from
11,708.65 to 3,555.16 s (3.29×). Speedup was 16.25× on the initial 126
and 3.08× on the other 204. On the difficult 106 the candidate solved
77 with a 2.29× speedup. The 30 timeouts cost 1,800 s and the 300
finishes cost 1,755.16 s. Each exceeds the entire 1,170.86 s target.

[Host samples](results/load-3e53910-60.csv) start after 87 pairs and
include a gap in collection. In 35 of 38 snapshots at least 70 other
C++ compilation processes were present. The mean of the solver processes'
CPU percentages reported by `ps` fell to 65.3% in one snapshot. These
are process lifetime averages. We kept the measured wall times unchanged.

The [certificate audit](results/certificates-3e53910.csv) covers 109
counterexamples and 191 proofs. The 299 unchanged files match hashes
from 45f75bd. The new p567 counterexample passed independent replay.
We also checked nine additional results outside the timed run, including
the seven new timeouts relative to 45f75bd.

Among the 156 solves common to 036f363, [all 15 increases](results/recheck-all-3e53910-60.csv)
were retested three times in rotating order. Five median increases
remained, totalling 0.62 s. The largest two were cal86 (8.46 to 8.77 s)
and qflexpress_divfive-p39 (1.26 to 1.52 s). The [threshold filter](results/recheck-3e53910-60.csv)
flagged qspiflash-p161. It went from 1.12 to 2.29 s in the full run
and from 1.26 to 0.73 s in the repeats by median.

[Seven regressions against 45f75bd](results/history-recheck-3e53910-60.csv)
were repeated three times with a third variant disabling adaptation.
The median includes every timeout at 60 s. The candidate solved 20
of the 21 attempts and 45f75bd solved 19. Disabling adaptation timed
out in all 21. These results overlap the other diagnostic runs.

| Model | 45f75bd median (s) | 3e53910 median (s) | Timeouts in 45f75bd / 3e53910 |
| --- | ---: | ---: | ---: |
| Problem05_label49+token_ring | 30.41 | 51.00 | 1 / 0 |
| Problem17_label44 | 41.80 | 33.25 | 1 / 1 |
| cv32e40x-p131 | 22.30 | 20.78 | 0 / 0 |
| cv32e40x-p144 | 33.90 | 25.82 | 0 / 0 |
| cv32e40x-p743 | 26.42 | 23.24 | 0 / 0 |
| veer_axi-p71 | 24.43 | 23.48 | 0 / 0 |
| veer_axi-p73 | 23.35 | 24.81 | 0 / 0 |

In the [separate fixed-CPU pairs](results/slow-recheck-3e53910-60.csv)
for all 30 models that lost at least 10 s against 45f75bd, 12 had a
higher median in the candidate. Four differences exceeded 5 s. These
were p131 (+14.98 s), fastfir_second-p45 (+8.83 s), p18 (+7.14 s) and
p568 (+5.40 s). The p131 direction reversed between the two groups of
trials. [Against 467af30](results/peak-recheck-3e53910-60.csv), 15
of 31 similarly selected models had a higher median.

The [six clock comparisons](results/clock-recheck-3e53910-60.csv)
showed p567 going from 26.66 to 16.12 s. Both medians on p151 were
timeouts. On [nine Sokoban models](results/bridge-recheck-3e53910-60.csv)
six medians increased, by at most 1.87 s. The paired clock change
does not run on those models.

### Second full run of the same 3e53910 binary

The [second run](results/all-3e53910-repeat-60.csv) started after the
first run's diagnostics. Both binaries were unchanged. The 32 jobs,
alternating order, model list and external timeout were also unchanged.
We saw no C++ compiler in the [50 host samples](results/load-3e53910-repeat-60.csv).
There was one 32 s gap. The median of the sampled CPU averages rose
from 77.61% to 99.38%. Values for short-lived processes can exceed
100% because of the sampling resolution.

The 166 baseline solves were among the 308 candidate solves. Total
time fell from 11,160.47 to 2,839.01 s (3.93×). The sample improved
14.16×, the other 204 cases 3.74×. Of the difficult 106, 84 finished
for a 2.73× speedup. The remaining 22 timeouts cost 1,320 s. Successful
runs cost 1,519.01 s. Both exceed the 1,116.05 s target.

All seven losses against 45f75bd returned under the deadline and p151
also finished in 48.79 s. The [308 certificate records](results/certificates-3e53910-repeat.csv)
use the same binary's verified files, including the separate checks on
models that missed the first deadline. No results were substituted into
either timing file.

[All 20 increases over 036f363](results/recheck-all-3e53910-repeat-60.csv)
were on the initial sample. Seven median increases remained after
three trials, totalling 0.032 s. Nine models were slower in both full
runs, none consistently met the 20% and 0.5 s threshold. On the
[six increases of at least 10 s over 45f75bd](results/history-recheck-3e53910-repeat-60.csv),
the largest median increase after three alternating pairs was 0.31 s
on fastfir_second-p45. All 36 runs finished in time.

### VSIDS queue experiment for fd44e2e

A local SAT query can finish while many potential decisions are still
queued. Previously the next query popped each remaining variable to
clear its membership bit. Now each variable stores the one-byte round
number of its most recent insertion. A pop still clears membership
immediately, so backtracking may reinsert the variable. A new query
discards the vectors and advances the round. Before reusing a number
the solver zeros the membership array.

The [development experiment](results/bucket-experiment-fd44e2e-60.csv)
used builds without LTO with and without this one change, one fixed
logical CPU per model and four alternating pairs per model. Up to 12
models ran concurrently. All 96 runs proved safety. Within each model,
the reported counts of generalizations, literal deletion attempts and
SAT calls agreed in every run. Summing the 12 CPU time medians gave
159.65 s before and 156.23 s after. Summed wall time medians were
160.54 and 157.11 s. The largest CPU improvement was p472 (7.32 to
6.22 s). The only increase was p18 (12.26 to 12.34 s).

### Full run for fd44e2e

[All 330 paired trials](results/all-fd44e2e-60.csv) took 11,222.137 s for
036f363 and 3,073.738 s for fd44e2e, a 3.6510× improvement. The candidate
solved 305 models (110 SAT, 195 UNSAT) against 162, retaining every
baseline solution. [All 305 certificates](results/certificates-fd44e2e.csv)
match the verified files from the repeat of 3e53910 byte for byte.
The 126 initial models gained 15.88×, the remaining 204 gained 3.46×,
and the 106 hardest gained 2.54× with 82 solved. The 25 timeouts cost
1,500 s and the successful runs 1,573.738 s. Either alone exceeds the
1,122.214 s target. The workspace suite passed 310 tests with 4 ignored.

[All 19 increases](results/recheck-all-fd44e2e-60.csv) against 036f363
occurred on the initial sample. Ten remained on three-trial medians
for a combined 0.050 s. The only one above both original thresholds,
[qspiflash-p133](results/recheck-fd44e2e-60.csv), went from 2.812 to
2.745 s on recheck. These rechecks do not change the full timings.

The queue experiment's small gain did not carry over to this full run.
On 71 common baseline solves previously taking more than 2 s, the same
baseline binary took 6% longer in aggregate. [Host samples](results/load-fd44e2e-60.csv)
have a gap between 15:32:46 and 15:33:18. All three losses against the
repeat of 3e53910 came back in [alternating trials](results/history-recheck-fd44e2e-60.csv).
Disabling adaptive search timed out in all nine runs.

In [three additional pairs per loss](results/bucket-recheck-fd44e2e-60.csv)
on fixed logical CPUs, each model had identical generalization,
literal removal and SAT call counts across all six solves. CPU time
medians in seconds were 18.64 → 16.99 for fastfir_second-p10,
11.37 → 14.95 for fastfir_second-p45 and 13.93 → 11.39 for
Piccolo_LUI_sanity. The p45 slowdown remains a risk despite its
opposite direction in the unpinned trials. The [11 slower cases against
3e53910](results/slow-recheck-fd44e2e-60.csv) saved 6.56 s on summed
paired medians. The [17 against 45f75bd](results/peak-recheck-fd44e2e-60.csv)
saved 0.04 s. The [nine bridge models](results/bridge-recheck-fd44e2e-60.csv)
saved 0.68 s. None of these samples establishes a full-suite speedup
over the preceding engine.

### Circular queue induction in 423b95a

[330 pairs](results/all-423b95a-60.csv) against 036f363 gave 11,140.260 s
and 2,735.171 s (4.0730×). All 163 baseline solves were retained. The
[308 audited results](results/certificates-423b95a.csv) include 109 SAT
and 199 UNSAT. All 304 shared solutions have identical certificate
hashes to fd44e2e. The 126 initial models gained 16.63×, the 204 others
3.87× and the hardest 106 gained 2.83× with 84 solved. The 22 timeouts
cost 1,320 s. The remaining trials alone cost 1,415.17 s against a total
budget of 1,114.03 s. The workspace suite passed 314 tests with 4 ignored.

The solver proved cv32e40x-p524 in 29.51 s using the automatic queue
invariant. The previous three losses, fastfir_second-p10, p45 and
Piccolo_LUI_sanity, returned in 40.87, 31.76 and 22.31 s. They do not
use this invariant. The sole loss against fd44e2e was veer_axi-p73,
previously solved in 39.49 s. Its 91,244 variables after preprocessing
exceed the queue detector's 80,000 limit. The loss remains in the totals.

* [Unpinned retries](results/history-recheck-423b95a-60.csv) gave median
  wall times of 27.48 s for fd44e2e and 40.34 s for 423b95a on p73.
  All three attempts with adaptive search disabled timed out.
* [Three pairs on one logical CPU](results/clock-recheck-423b95a-60.csv)
  gave median CPU times of 36.31 and 32.56 s. All six traces reached
  the error in 31 steps with identical IC3 counts. The separate
  [recheck of increases over 10 s](results/slow-recheck-423b95a-60.csv)
  gave median wall times of 42.99 and 38.54 s for p73 and 13.16 and
  13.90 s for Problem14_label52. The p73 slowdown depends on the trial.
* Rechecking the [two large increases over the 3e53910 repeat](results/peak-recheck-423b95a-60.csv)
  gave slightly lower medians on both. The [nine bridge models](results/bridge-recheck-423b95a-60.csv)
  took 1.37 s longer on summed medians than fd44e2e.
* [All 13 increases over 036f363](results/recheck-all-423b95a-60.csv)
  were on the initial sample. Six persisted on medians, totalling
  0.042 s of increases. [None crossed both thresholds](results/recheck-423b95a-60.csv).
  [Host samples](results/load-423b95a-60.csv) cover the timed run.

The [queue variants](queue_variants.py) use the original AAG converted
with aigtoaig. Run `python3 benchmarks/queue_variants.py p524.aag variants`
and convert the generated AAGs to binary before running IC3 with
`--cert`. For both input and register permutations and invert-hold,
the solver constructed the 744-state invariant. Three other changes
(inverted-input, reversed-guard and invert-valid) yielded ordinary IC3
proofs. Reversed-error violated safety initially. Reset-release made
the property false on step 3 even though the added condition vanishes
after reset. Certifaiger validated all six proofs and both traces.
The variants are outside the timed suite.

## Earlier sampled induction and constants after reset (6804646)

[All 330 pairs](results/all-6804646-60.csv) took 11,083.46 s for 036f363
and 2,566.75 s for 6804646, a 4.3181× speedup. The candidate retained
all 164 baseline solves and all 308 solves from 423b95a. It solved 310
models, 110 SAT and 200 UNSAT. The 126 development models gained 18.61×,
the other 204 gained 4.11× and the 106 hard models gained 3.01× with 86
solved. The 20 timeouts cost 1,200 s and the solved cases cost 1,366.75 s.
Each exceeds the total budget of 1,108.35 s. The workspace suite passed
316 tests with 4 ignored.

* b5869f0 moves sampled induction earlier on verified stage sequences.
  fastfir_second-p10 went from 40.87 to 18.89 s and p45 from 31.76 to
  8.46 s. The [isolated comparison](results/sampled-pairs-b5869f0-60.csv)
  against 423b95a also improved the CPU medians for p10, p45 and p50.
* 6804646 checks whether symbolic constants after reset suffice for a
  two-step invariant. cv32e40x-p193 went from a timeout to 17.28 s.
  The other gain, veer_axi-p73, returned in 44.67 s with a 31-step trace.
  It was already solved in earlier runs and remains sensitive to load.
* [All 310 certificates](results/certificates-6804646.csv) passed.
  Of 308 shared witnesses, 307 had the same SHA-256 as 423b95a. For
  fastfir_second-p50, check_split.py ran all nine Certifaiger checks,
  using check_induction for both cofactors and ABC for Transition.
  The p193 proof matched the development proof byte for byte. The direct
  checker took 923.77 s including 770.84 s for Transition. Independent
  checking is outside the timing window for both solvers.

[All 16 increases over 036f363](results/recheck-all-6804646-60.csv)
occurred in the development set. Seven persisted on three-run medians
with a total increase of 0.037 s.
[None crossed both thresholds](results/recheck-6804646-60.csv).
The [nine bridge models](results/bridge-recheck-6804646-60.csv)
took 49.56 and 52.66 s on summed medians against 423b95a.
[Host samples](results/load-6804646-60.csv) cover the timed run.

Against 423b95a, Problem17_label44 and cv32e40x-p18 slowed by more
than 10 s. [Three alternating pairs per model](results/slow-recheck-6804646-60.csv)
gave wall medians of 32.60 → 35.25 s and 15.60 → 15.60 s.
[Repeating against fd44e2e](results/peak-recheck-6804646-60.csv) gave
31.68 → 42.91 s and 29.72 → 29.28 s. One fd44e2e run timed out.

[Clock model pairs](results/clock-recheck-6804646-60.csv) against 423b95a
gave CPU medians of 41.97 → 50.16 s on p151, 28.79 → 24.48 s on p524,
and 44.08 → 52.27 s on p73. One 6804646 run on p151 timed out.
[Four further pairs on different cores](results/cpu-recheck-6804646-60.csv)
with debug logging gave 28.61 → 28.22 s for Problem17_label44, 29.41 →
29.07 s for p151 and 28.96 → 28.38 s for p73. All 24 runs solved.
All eight Problem17_label44 runs expanded the same 11 targets with
identical case and predecessor counts. Completed runs on p151 and p73
respectively used 13,571 and 1,649 SAT queries in both versions.
The timing differences varied between batches. No rerun replaces a
trial in the 330-model comparison.

### Decoder projection in 35b5f29

The [paired run](results/all-35b5f29-60.csv) of 330 models with a 60 s
external limit, one single-threaded engine per model and 32 jobs took
11,136.065 s for 036f363 and 2,641.468 s for 35b5f29 (4.22×). It includes
startup, parsing and preprocessing. The 21 timeouts cost 1,260 s, while
the 309 finishes took 1,381.47 s. Each part exceeds the 10× budget of
1,113.61 s. The original 126 models improved by 17.74×, the other 204 by
4.00× and the 106 hard models by 2.96× with 85 solved. The [load samples](results/load-35b5f29-60.csv)
show up to two concurrent C++ compiler processes unrelated to this build.
The full run retains all timeouts and uses no replacement timings.

The candidate solved all 163 baseline finishes. Of the [14 slower pairs](results/recheck-all-35b5f29-60.csv),
eight remained slower by median in three repetitions, adding 0.0365 s
in total. None crossed the [regression threshold](results/recheck-35b5f29-60.csv).
The [certificate records](results/certificates-35b5f29.csv) cover 110
traces and 199 proofs. All 308 common finishes with 6804646 have identical
witness hashes. The new cv32e40x-p530 proof passed all nine Certifaiger
checks in 64.75 s outside the timed run. The solver took 24.93 s and
used 235 clauses learned over 42 control bits and seven predicates.
The auxiliary proof describes a decoder class and six varying operands.
Restoring its clauses requires checking the reset prefix and both phases
of the original circuit. The [extra models](queue_variants.py) test two
independent input and state permutations and a reset-release error.
All three passed witness checking.

Relative to 6804646, total time increased by 74.72 s. Two previous
finishes timed out. [Three alternating trials](results/history-recheck-35b5f29-60.csv)
again lost Problem17_label44 once, with medians of 30.12 → 32.60 s.
Both versions finished cv32e40x-p151 in all three, at 43.85 → 33.93 s.
Disabling adaptation timed out in all six runs. In [four more pairs on
fixed cores](results/clock-recheck-35b5f29-60.csv), all 24 runs on these
two models and veer_axi-p73 finished. Median CPU time for Problem17_label44
increased from 34.78 to 37.28 s with identical branch and predecessor
counts across 11 targets. For p151 it changed from 38.23 to 38.15 s
with 1,280 generalizations and 13,571 outer SAT calls in each run.
Neither model entered the new auxiliary IC3 proof.

The [three increases over 10 s](results/slow-recheck-35b5f29-60.csv)
relative to 6804646 all finished in three more pairs per model.
Problem17_label44 and fastfir_second-p10 were slower by 1.38 and 6.93 s
by median. The increase on cv32e40x-p131 reversed in this test. [Against
423b95a](results/peak-recheck-35b5f29-60.csv), p131 remained slower by
12.64 s. [Nine Sokoban comparisons](results/bridge-recheck-35b5f29-60.csv)
with 6804646 had no losses. These groups overlap.

[Four further pairs on a different core](results/cpu-recheck-35b5f29-60.csv)
reduced the p10 difference to 11.00 → 11.35 s of CPU time. Each run
reported 113 generalizations and 228 outer SAT queries. All timings
include the full process. Additional certificate generation and checking
were done after the 330-model timed run.

### Projecting guards and scheduling paired IC3 in 7d1d1b2

The new projection does four forward and reverse passes of bounded
variable elimination and compacts variable indices. On two models, the
[prototype trials](results/projection-trials-31cdbb1.csv) compare one pass
without growth (0), four rounds with at most two extra clauses (6), and
compaction after four rounds (7). In the clock search a fresh frame can
now trigger an earlier switch. The number of lemmas at the frontier
relative to the mean over previous noninitial frames influences whether
to prefer retaining literals from parent lemmas.

The full run solved 312 models, with 16.71× on the initial 126 and
3.82× on the other 204. Of the 106 hard models, 88 finished for 2.80×.
The 18 timeouts cost 1,080 s and the 312 finishes took 1,704.20 s.
Either a change to solved cases alone or a change to timeouts alone would
leave very little or no time for the other group within 1,120.39 s.
The [110 traces and 202 proofs](results/certificates-7d1d1b2.csv) all
passed. Of 309 retained results, 306 have the same SHA-256 as 35b5f29.
The p179 proof passed direct checking. The p585 and p608 proofs matched
previously checked certificates byte for byte.

Against 036f363 no solve was lost. The [15 slower results](results/recheck-all-7d1d1b2-60.csv)
were all in the initial sample. Six still had slower medians, with
0.036 s total excess. Against 35b5f29 we recovered xepic_a17-p0 in
44.61 s, Problem17_label44 in 59.65 s and p151 in 58.82 s. These saved
16.92 s, while the 309 common finishes took 159.65 s more. Overall cost
rose by 142.73 s. The [four fixed-core pairs](results/clock-recheck-7d1d1b2-60.csv)
still include one new timeout on Problem17_label44, down from two.
On p151 the old build timed out once and the new build finished all four.
Wall medians including timeouts changed from 56.38 to 55.90 s on
Problem17_label44, 43.20 to 41.05 s on p151, 38.36 to 33.51 s on p131
and 34.86 to 27.42 s on Problem15_label46.

[Three alternating pairs](results/slow-recheck-7d1d1b2-60.csv) on each of
eight increases of at least 10 s against 35b5f29 reversed the direction
on p193, p530 and example_95. Both versions timed out once on example_95.
Five higher medians totaled 35.68 s of excess. [Seven checks against
6804646](results/peak-recheck-7d1d1b2-60.csv) include two new timeouts and
one old timeout on Problem05_label49+token_ring.06. [Nine Sokoban
checks](results/bridge-recheck-7d1d1b2-60.csv) had no losses. Repeats
ran during other work and do not replace the paired full run.

[Four further alternating pairs on fixed cores](results/isolated-recheck-7d1d1b2-60.csv)
covered the five persistent increases and example_95, with two models
at a time. All 48 runs finished. Wall medians changed from 9.24 to 8.37 s
on Problem15_label35, where the outer projection changed. The three
Problem14 models follow the existing loop search and all found a trace
at depth 18. Medians rose from 6.82 to 6.98 s on label18, 6.90 to 7.52 s
on label52 and 6.96 to 7.01 s on label53. On mem_slave_tlm the median
went from 10.34 to 10.28 s and on example_95 from 11.96 to 12.28 s.

### Propagating loop proposals and checking closure in groups in e70d5a0

The [330 pairs against 036f363](results/all-e70d5a0-60.csv) ran with
32 workers and a 60 s wall limit per process. All 163 baseline solves
were retained. The candidate solved 311, including 110 SAT and 201 UNSAT.
Total time fell from 11,274.56 to 2,738.53 s (4.12×). The 19 timeouts
alone cost 1,140 s against the 1,127.46 s target. The original 126
models sped up 15.57×, the other 204 sped up 3.91×, and the 106 on
which the official rIC3 took over 60 s or failed sped up 2.83×.
The latter group accounted for 2,239.36 s. These models were used
in tuning. The [load log](results/load-e70d5a0-60.csv) includes two
samples with C++ compilation during the run.

[All 311 certificates](results/certificates-e70d5a0.csv) passed.
305 had identical hashes to 7d1d1b2. An extra proof of xepic_a17-p0
passed outside the timed run. Of the [15 increases against the baseline](results/recheck-all-e70d5a0-60.csv),
seven still had higher wall medians after three alternating repetitions,
totaling 0.043 s of excess. The [flagged case](results/recheck-e70d5a0-60.csv)
qspiflash_dualflexpress_divfive-p133 improved from 2.76 to 2.65 s on repeat.

Compared with 7d1d1b2, the four Problem14 loop searches fell from
104.31 to 14.50 s combined. Across all 330 models the reduction was
45.67 s. xepic_a17-p0 timed out after taking 44.61 s previously.
[Three repeats including the adaptive switch](results/history-recheck-e70d5a0-60.csv)
had two timeouts on each build and three with the switch off.
[Three fixed-core pairs](results/slow-recheck-e70d5a0-60.csv) on each
of the six increases of at least 10 s had one timeout per build on
xepic_a17-p0. Four increases persisted, totaling 22.22 s. These include
12.47 s on p743 and 7.27 s on veer_axi-p73. The [six checks against
6804646](results/peak-recheck-e70d5a0-60.csv) had one new timeout on
veer_axi-p73. The [nine Sokoban pairs of builds](results/bridge-recheck-e70d5a0-60.csv)
had no losses.

[Four alternating pairs on fixed cores](results/clock-recheck-e70d5a0-60.csv)
showed Problem14 wall medians falling from 9.59–17.19 to 3.13–3.69 s.
p144 fell from 36.48 to 31.46 s. p743 rose from 31.20 to 38.95 s despite
unchanged outer IC3 counters. [Four more pairs](results/isolated-recheck-e70d5a0-60.csv)
with two concurrent models still showed p743 increasing from 26.69 to
30.07 s. On xepic_a17-p0 the median fell from 51.31 to 41.92 s, with one
new timeout. Repeats ran alongside other work. They do not replace any
full-run timeouts.

## Earlier clock pairing on wide inputs (b6da0c7)

The [paired run](results/all-b6da0c7-60.csv) retained all 162 baseline
solves and finished the same 311 models as e70d5a0. All 110 traces and
201 proofs [passed verification](results/certificates-b6da0c7.csv), with
matching certificate hashes reused. xepic_a17-p0 passed separately after
the deadline and is charged 60 s. The 19 timeouts alone exceed the
1,125.38 s target. Solved models still cost 1,575.29 s. The original 126,
remaining 204 and official 106 hard models sped up by 17.09×, 3.93× and
2.84× respectively. The [load samples](results/load-b6da0c7-60.csv)
include up to two compiler processes. The 23.23 s aggregate improvement
over e70d5a0 is small relative to timing variability.

The [replay messages](results/routes-b6da0c7.csv) associate the certificate
hashes with the successful search where identifiable. Run
`python3 -B benchmarks/routes.py benchmarks/results/{all-b6da0c7-60,certificates-b6da0c7,routes-b6da0c7}.csv`
in Bash to reproduce whole-run costs grouped by that evidence. The 15 paired
proofs cost 349.28 s. The 81 traces sharing a generic message cost 171.44 s.
A single run may try several algorithms sequentially.
No attribution is possible for 96 solves.

[Three repeat pairs](results/recheck-all-b6da0c7-60.csv) retained six
of 14 first-pass slowdowns against 036f363, totaling 0.039 s in median
increases. The [only increase of at least 10 s](results/slow-recheck-b6da0c7-60.csv)
against e70d5a0 reversed on repeat. [Five of six against 6804646](results/peak-recheck-b6da0c7-60.csv)
persisted, totaling 3.90 s. [Nine Sokoban models](results/bridge-recheck-b6da0c7-60.csv)
had no lost solves. In [four alternating pairs on fixed cores](results/clock-recheck-b6da0c7-60.csv),
veer_axi-p71 switched after 256 generalizations instead of 1,281 and the
wall median fell from 25.48 to 22.27 s despite a first-pass rise from
28.48 to 36.21 s. Both builds timed out four times each on veer-p7.

## Stage history for delayed comparisons (1b60714)

The [paired 330-model run](results/all-1b60714-60.csv) retained all 165
baseline solves and produced [204 checked proofs and 109 checked traces](results/certificates-1b60714.csv).
The original sample, remaining 204 and official 106 hard models sped up
by 18.11×, 4.31× and 3.15×. Of the 106, 89 finished. The 17 timeouts
cost 1,020 s, and the 313 solves cost 1,426.05 s. The 10× budget was
1,108.35 s. Untimed checks also passed for xepic_a17-p0 and veer_axi-p73,
both still charged as timeouts.

[Replay diagnostics](results/routes-1b60714.csv) identify three new proofs
using history bits and five-step induction. Piccolo_ADD, BGEU and SUB cost
38.68, 29.50 and 51.52 s, a joint gain of 60.30 s over b6da0c7. All twelve
[fixed-core repeats](results/pipeline-recheck-1b60714-60.csv) finished.
Each proof passed all nine Certifaiger checks, including a structural check
of the transition miter. ABC also checked the transition miters of the
byte-identical development proofs. The [load samples](results/load-1b60714-60.csv)
show no concurrent C++ compilations. Common solves got faster for the
unchanged baseline too, with a median time ratio of 0.921 across rounds.
The change cannot account for the entire 269.24 s difference.

All 16 slowdowns against 036f363 occurred in the original 126. Seven
[remained on repeat](results/recheck-all-1b60714-60.csv), totaling 0.037 s
in median increases. [Three pairs on fixed cores](results/slow-recheck-1b60714-60.csv)
against b6da0c7 showed increases of 2.30 s on veer_axi-p73 and 3.17 s on
example_95. The former was the only lost solve. Its median increased
by 1.85 s [against 6804646](results/peak-recheck-1b60714-60.csv).
[Another three trials](results/history-recheck-1b60714-60.csv) showed
a decrease from 31.04 to 24.38 s against b6da0c7 and three timeouts
with adaptive search disabled. All [nine Sokoban models](results/bridge-recheck-1b60714-60.csv)
finished in both builds on each repeat.

## Preserve the unrolled pipeline between bit comparisons (ce6f697)

The [330-model run](results/all-ce6f697-60.csv) retained all 166 baseline
solves. The 126 original models sped up by 16.89×, the other 204 by 4.40×
and the 106 hard models by 3.25×. Of the latter, 90 finished. [All 204
proofs and 110 traces passed verification](results/certificates-ce6f697.csv).
Across the 313 common solves, all replay certificate hashes matched
1b60714. The extra verified trace was veer_axi-p73 at 25.14 s. A separate
check of xepic_a17-p0 passed outside the timed run. Its timeout still
counts as 60 s. The 314 finishes alone used 1,442.39 s against a total
budget of 1,108.32 s.

The CaDiCaL instances used by the five-step pipeline check now skip
search-time simplification. [Replay diagnostics](results/routes-ce6f697.csv)
identified three such solves. Piccolo_ADD, BGEU and SUB used 26.11,
19.27 and 32.03 s, saving 42.28 s together compared with 1b60714.
The [first four-pair repeat](results/pipeline-recheck-ce6f697-60.csv)
overlapped another pinned experiment on CPU 9 for ADD. Its wall times
include one timeout in 1b60714. The [full-run load log](results/load-ce6f697-60.csv)
recorded two unrelated C++ compiler processes in two samples.

All 14 increases against 036f363 were in the initial sample. After
[three repeats](results/recheck-all-ce6f697-60.csv), seven median increases
remained, totaling 0.041 s. [The nine Sokoban models](results/bridge-recheck-ce6f697-60.csv)
had no losses. Relative to 1b60714, three models slowed by over 10 s.
[Fixed-core medians](results/slow-recheck-ce6f697-60.csv) rose by 4.19 s
on cv32e40x-p131 and 2.04 s on p151 and fell by 0.21 s on veer_axi-p71.
All three used paired IC3, as did the recovered veer_axi-p73 trace.

[Four further alternating pairs](results/isolated-recheck-ce6f697-60.csv)
assigned each of these six models a distinct logical CPU without
another pinned job on it. Each solve had a 60 s external deadline.
The reference in this file is 1b60714. The wall medians in seconds were

| Model | 1b60714 | ce6f697 |
| --- | ---: | ---: |
| Piccolo_ADD | 22.96 | 13.40 |
| Piccolo_BGEU | 12.90 | 8.95 |
| Piccolo_SUB | 25.54 | 13.91 |
| cv32e40x-p131 | 18.46 | 18.48 |
| cv32e40x-p151 | 24.28 | 24.60 |
| veer_axi-p71 | 20.40 | 20.65 |

The three large increases did not recur at their original magnitude.
The smaller increases remain in the data. Repeats do not replace any
of the 330 primary observations.

### Choosing a paired search from literal deletion feedback in 3f8dbca

The first search can now switch to a clock pair after 128
generalizations at level eight or deeper when learning over internal
signals on a bus narrower than 1,024 bits. This applies only to a
scheduled retry without an outstanding wide probe. When both searches
use internal signals, the second skips the parent preference if the
first attempted at least 128 generalizations and succeeded in fewer
than a quarter of all literal deletion attempts.

Two exploratory comparisons used development builds, three alternating
trials per model on a fixed CPU and a 90 s external deadline.
[Earlier switching alone](results/clock-handoff-3f8dbca-90.csv)
reduced the median CPU time for cv32e40x-p667 from 13.33 to 11.96 s.
[Always dropping the parent preference in the internal retry](results/clock-order-3f8dbca-90.csv)
improved p667 from 11.88 to 4.07 s but increased p144 from 21.49 to
28.18 s. Both variants timed out three times each on veer-p7.
The observed deletion rates on p667 and p144 informed the cutoff.
These models were used for tuning.

The [full run](results/all-3f8dbca-60.csv) solved the same 314 models
as ce6f697 and all 167 solved by 036f363. It took 2,252.85 s overall.
It achieved 16.95× on the original sample, 4.69× on its complement and
3.42× on the difficult set with 90 of 106 solved. Even excluding the
960 s charged for timeouts leaves 1,292.85 s against a total target of
1,104.58 s. [Host load samples](results/load-3f8dbca-60.csv) include
unrelated C++ compilation in ten samples. Changes in full-run time
include variation on models unaffected by this patch.

Of the 17 first-run increases against 036f363, 16 were in the original
sample. In [three repeats per model](results/recheck-all-3f8dbca-60.csv),
11 median increases remained, totaling 0.155 s. The other initial
increase, cal86, changed from 4.48 vs 5.73 s to 4.37 vs 3.97 s.
The only increase exceeding 10 s against ce6f697 was veer_axi-p73,
up from 25.14 to 52.27 s. Its [three repeat medians](results/slow-recheck-3f8dbca-60.csv)
were 35.41 and 32.67 s. Both binaries solved all
[nine Sokoban models](results/bridge-recheck-3f8dbca-60.csv) on each repeat.

[Four alternating pairs on fixed CPUs](results/clock-recheck-3f8dbca-60.csv)
compared the release binaries with 60 s deadlines and debug logging.
The following times are wall medians. Counts refer to the first IC3
search only.

| cv32e40x model | Generalizations | ce6f697 (s) | 3f8dbca (s) |
| --- | ---: | ---: | ---: |
| p144 | 512 → 136 | 25.34 | 23.34 |
| p664 | 255 → 255 | 1.35 | 1.91 |
| p667 | 512 → 128 | 15.22 | 4.90 |
| p743 | 512 → 128 | 23.78 | 24.18 |
| p767 | 405 → 405 | 11.10 | 10.96 |

The [certificate audit](results/certificates-3f8dbca.csv) covers all
204 proofs and 110 traces. Of the 314 hashes, 313 matched ce6f697.
The new p667 proof passed an independent check. The [replay logs](results/routes-3f8dbca.csv)
show 296 clauses in its paired invariant, down from 577. Both versions
produced the same 31-step p73 witness. A further proof for xepic_a17-p0
passed outside the timed run and its 60 s charge remains unchanged.

## d4cf728 limits clock path clauses by polarity

This [full run](results/all-d4cf728-60.csv) took 224.79 s longer than
3f8dbca. It kept all 165 baseline solves. Of the [13 first-pass
slowdowns](results/recheck-all-d4cf728-60.csv) against 036f363, five
persisted on wall medians, costing 0.052 s in total. The only solve lost
against 3f8dbca was cv32e40x-p151. It falls below the input threshold
for polarity trimming. Its wall medians rose from 28.46 to 29.55 s on
[paired repeats](results/slow-recheck-d4cf728-60.csv) and from 24.48
to 29.78 s on [three-way repeats](results/history-recheck-d4cf728-60.csv).
Disabling adaptation timed out on all three trials. Both versions
produced the same 889-clause proof outside the timed run. The timeout
still costs 60 s.

[Three alternating pairs on fixed CPUs](results/polarity-recheck-d4cf728-60.csv)
with debug logging put veer_axi-p73 at 31.38 and 27.04 s, a smaller gain
than 52.27 to 17.19 s in the full runs. The first-pass increase for p71
from 28.46 to 42.08 s did not recur in this group (27.18 to 25.68 s).
Both binaries timed out each time on veer-p7. The [audit](results/certificates-d4cf728.csv)
covers 203 proofs and 110 counterexamples. The only changed certificate
among the 313 common solves was p73. Its new 31-step trace passed
simulation. Both p151 and xepic_a17-p0 passed additional proof checks
outside the deadline.

## e11c703 screens individual reset literals with bit-parallel simulation

The [full run](results/all-e11c703-60.csv) recovered cv32e40x-p151 at
42.84 s and retained all 164 baseline solves. The 106 hard models
accounted for 1,931.21 s, with 90 solved and a 3.29× ratio. The same
314 models finished as in 3f8dbca, with 114.84 s more wall time in total.
The [180 s repeats](results/extended-e11c703-180.csv) solved only
xepic_a17-p0 in 54.04 s, with all 16 baseline runs timing out.
Its separately checked proof does not change the official 60 s charge.

Of [12 first-pass slowdowns](results/recheck-all-e11c703-60.csv)
against 036f363, five persisted on medians, totaling 0.039 s.
[Three regressions above 10 s](results/slow-recheck-e11c703-60.csv)
against d4cf728 included mem_slave_tlm.4.cil, whose median rose
from 20.00 to 25.78 s. In a [second set](results/systemc-recheck-e11c703-60.csv)
it rose from 20.89 to 28.09 s, though the candidate was faster in
two pairs by less than 0.4 s each. Both this model and p151 have
environment constraints and skip the reset pass.

[Projection alone](results/reset-projection-e11c703.csv) took
59.94 and 44.03 s on sums of six development medians. On the
[release binaries](results/reset-recheck-e11c703-60.csv) the sums
of end-to-end wall medians were 99.23 and 82.22 s. The latter runs
included debug logging and overlapped builds and proof checks.
All [five further pairs for cal191](results/reset-repeat-e11c703-60.csv)
slowed down, with a median paired increase of 0.80 s.
[Five other affected models](results/reset-extra-e11c703-60.csv)
improved on aggregate, with cal122 slower by 0.10 s.
All 11 changed proofs passed verification. The [certificate list](results/certificates-e11c703.csv)
covers all 204 safe and 110 unsafe results.

### Local equivalence checks during reset projection in f0c35b0

Only merge signals if a four-level window refutes both ways they
can disagree. Its boundary is unconstrained. Skip constant simulation
signatures and disable inprocessing in the projection solver.
The [full run](results/all-f0c35b0-60.csv) retained every baseline solve
and finished 21.97 s ahead of e11c703, still 92.87 s behind 3f8dbca.
The [314 certificates](results/certificates-f0c35b0.csv) passed verification,
including fresh checks for the 11 changed proofs. New [replay markers](results/routes-f0c35b0.csv)
reduced unclassified solves from 96 to 11.

In three alternating release pairs per model on fixed logical CPUs,
the sum of wall medians fell from 61.45 to 41.19 s on the
[six development cases](results/reset-recheck-f0c35b0-60.csv) and rose
from 22.97 to 25.51 s on the [five remaining cases](results/reset-extra-f0c35b0-60.csv).
cal143 and cal154 slowed in all three pairs. These trials overlapped
validation jobs. Two [large first-run regressions](results/slow-recheck-f0c35b0-60.csv)
on cv32e40x-p131 and p530 shrank to 1.19 and 0.54 s by wall medians.
Both produced unchanged certificates. Of 14 first-run slowdowns against
036f363, [seven](results/recheck-all-f0c35b0-60.csv) persisted by
median for a combined 0.033 s increase.

### Sharing successor exclusions across word regions (a58ba1d)

The [330 paired runs](results/all-a58ba1d-60.csv) took 11,473.00 s on
036f363 and 3,054.63 s on a58ba1d, a 3.76× speedup. The initial 126
cases gave 14.94×, the remaining 204 gave 3.55×, and 85 of 106 hard
cases finished at 2.64× for that group. All [308 timed answers](results/certificates-a58ba1d.csv)
passed verification. Of 307 common solves with f0c35b0, only the two
[word-region proofs](results/words-recheck-a58ba1d-60.csv) changed.
The separate verification run covered 315 cases including the seven
losses. All 162 baseline solves were retained. Of 16 first-run slowdowns
against 036f363, [six](results/recheck-all-a58ba1d-60.csv) remained by
median with a combined increase of 0.044 s.

Compared with f0c35b0 the baseline itself took 419.52 s longer.
[Three paired repeats of the seven losses](results/history-recheck-a58ba1d-60.csv)
gave three timeouts per version. Medians rose by 8.05, 7.29 and 14.32 s
on cv32e40x-p131, p530 and p743. [Five concurrent pairs](results/words-repeat-a58ba1d-60.csv)
with debug logging and fixed CPU affinity completed all three rounds.
The differences between wall medians shrank to +0.12, −0.12 and +1.28 s.
The mem_slave median rose from 23.64 to 25.48 s under the first load,
then fell from 11.30 to 10.46 s at lower concurrency. The one recovered
case xepic_a17-p0 [timed out in both versions](results/xepic-recheck-a58ba1d-60.csv)
on all three initial repeats. Neither outcome was stable.

For [22 other slowdowns of at least 10 s](results/slow-recheck-a58ba1d-60.csv),
16 remained slower by medians and 13 by median paired difference.
Only one was slower in every pair. The [24 comparisons with 6804646](results/peak-recheck-a58ba1d-60.csv)
gave 11, eight and one respectively. [Nine Sokoban cases](results/bridge-recheck-a58ba1d-60.csv)
had four higher wall medians. Repeats do not replace the original timings.

### Incremental word-region checks and SAT watch prefetch (37f2691)

The [330 paired runs](results/all-37f2691-60.csv) took 11,196.44 s on
036f363 and 2,405.20 s on 37f2691, a 4.66× speedup. The initial 126 cases
gave 16.05× and the remaining 204 gave 4.44×. The 106 hard cases accounted
for 1,936.96 s, with 90 solved and a 3.28× speedup. [All timed answers](results/certificates-37f2691.csv)
passed verification, including 204 proofs and 110 counterexamples.
All 307 common solves with a58ba1d retained the same certificate hashes.
The [12 first-run slowdowns against 036f363](results/recheck-all-37f2691-60.csv)
all fell within the original sample. Six remained slower by medians
for a combined increase of 0.034 s. All 163 baseline solves were retained.

All seven losses in a58ba1d recovered. The one new timeout xepic_a17-p0
[finished on all three repeats](results/history-recheck-37f2691-60.csv) on
37f2691, with one timeout on a58ba1d. The medians rose from 42.87 to
43.22 s. On [two other cases at least 10 s slower](results/slow-recheck-37f2691-60.csv),
the Piccolo_LUI_sanity median fell by 0.56 s and p151 rose by 0.65 s.
[Separate fixed-core trials](results/watch-recheck-37f2691-60.csv) on
four paired proofs gave 11 wins in 12 pairs, with wall medians totaling
102.25 s and 91.99 s respectively. This time p151 was faster in each
pair. The [two word-region cases](results/words-recheck-37f2691-60.csv)
fell from 14.32 to 13.07 s by summed medians. Five of [nine Sokoban cases](results/bridge-recheck-37f2691-60.csv)
had higher medians. Repeats overlapped validation and the two changes
were built together. No repeat replaced the first timed run.

### Specialize the pipeline comparison and limit branch simplification (59f9851)

The [paired 330-case run](results/all-59f9851-60.csv) took 11,094.27 s on
036f363 and 2,295.19 s on 59f9851, a 4.83× speedup. The candidate retained
all 164 baseline solves and added 150. The initial 126 cases gave 18.38×,
the remaining 204 gave 4.60×, and the hard 106 gave 3.37× with 90 solves.
The hard group cost 1,885.05 s. Of the 1,109.43 s budget for 10×, the 16
timeouts alone consumed 960 s. All [204 proofs and 110 traces](results/certificates-59f9851.csv)
passed verification. All 314 SHA-256 values matched 37f2691. The
[13 initial slowdowns](results/recheck-all-59f9851-60.csv) against 036f363
left seven slower medians with a combined increase of 0.072 s.

700780b propagates the necessary guard after proving the history lemmas,
merges equal gates and prunes the comparison formula. The [three pipeline
cases](results/pipeline-recheck-59f9851-60.csv) improved in every pair of
fixed-core repeats, with summed wall medians falling from 56.59 to 42.46 s.
59f9851 disables inprocessing in the per-branch backward solver. The
[five backward cases](results/backward-recheck-59f9851-60.csv) rose from
91.12 to 91.88 s in full runs, while summed repeat medians fell from 73.01
to 67.47 s, mainly on Problem17_label44. Only six of 15 pairs improved.

Relative to 37f2691, [p131](results/slow-recheck-59f9851-60.csv) rose
from 27.82 to 42.20 s, then fell from 21.66 to 21.40 s by repeat medians.
Both versions proved 802 clauses. Seven of [nine Sokoban models](results/bridge-recheck-59f9851-60.csv)
had higher medians. Level 10, level 66 and Problem15_label35 slowed in all
three pairs. In [four more trials](results/repeat-59f9851-60.csv) with
reversed starting order on fixed cores, the candidate was slower in three,
two and two pairs respectively. Repeats overlapped validation. No repeat
replaced any full-suite result.

## Fixed-time comparisons in f5e87fa

The [330 paired runs](results/all-f5e87fa-60.csv) retained all 163 baseline
solves and added 151. The ratio was 4.88× overall, 17.26× on the initial
126, 4.65× on the remaining 204 and 3.41× on the hard 106. The hard group
accounted for 1,863.78 s. All [204 proofs and 110 traces](results/certificates-f5e87fa.csv)
matched the verified SHA-256 values from 59f9851. Of [13 initial slowdowns](results/recheck-all-f5e87fa-60.csv)
against 036f363, eight had higher medians after three paired repeats, adding
0.046 s in total. [p133](results/recheck-f5e87fa-60.csv) improved in all three.

Slicing the fixed comparison at step 19 reduced the variable count on
xepic_a17-p0 from 194,837 to 165,174. [Three fixed-core repeats](results/guarded-window-recheck-f5e87fa-60.csv)
improved from 49.26 to 39.06 s by median. Both full runs charged 60 s on
that model, so the small drop in total time cannot be attributed to slicing.

Compared with 59f9851, [six cases](results/extra-recheck-f5e87fa-60.csv)
took 5–10 s longer in the full comparison. Five had higher repeat medians.
p568 and [Sokoban level 27](results/bridge-recheck-f5e87fa-60.csv) were slower
in all three pairs, then faster in three of [four additional pairs](results/repeat-f5e87fa-60.csv)
under different load. Problem17_label44 improved in three of six pairs across
the first set and [separate backward repeats](results/backward-recheck-f5e87fa-60.csv).
No repeat replaced a full-suite result.

### 34a00a5

Relaxing wide constraints on the second clock phase gave 16.90× on the
initial 126, 4.40× on the remaining 204 and 3.25× on the 106 hard models.
The hard group took 1,959.48 s. All [203 proofs and 110 traces](results/certificates-34a00a5.csv)
passed verification, including 302 identical to f5e87fa. Of [15 initial
slowdowns](results/recheck-all-34a00a5-60.csv) against 036f363, eight had
higher repeat medians, adding 0.039 s across those eight.

Relative to f5e87fa, Problem05_label49+token_ring went from 43.08 s to a
timeout. It finished in [all three repeats](results/history-recheck-34a00a5-60.csv)
before the clock search. Its full-suite charge remains 60 s. The
[12 models with relaxed constraints](results/projection-clock-recheck-34a00a5-60.csv)
took 196.11 and 184.34 s in the two full runs. The sums of fixed-core
medians were 113.23 and 92.82 s. Five medians increased. p129, p472 and p567
slowed down in every pair. The proof for p129 grew from 43 to 432 lemmas.
On p567 an infeasible trace triggered a second search under all constraints.

p129 also slowed down consistently in the [four cases with increases of
at least 10 s among solved models](results/slow-recheck-34a00a5-60.csv).
The median difference for p743 changed sign in [separate clock repeats](results/unchanged-clock-recheck-34a00a5-60.csv).
None of the [nine Sokoban cases](results/bridge-recheck-34a00a5-60.csv)
slowed down in all three pairs.

### e8327cc

Keeping both phases when broad obligations resist generalization gave
17.76× on the original 126, 4.58× on the remaining 204 and 3.36× on the
hard 106. Those 106 took 1,891.91 s. All [204 proofs and 110 traces](results/certificates-e8327cc.csv)
passed verification. The first 17 s of the paired run overlapped with up
to five single-thread diagnostic jobs on the same host. See the [load
samples](results/load-e8327cc-60.csv). Eight of [14 initial slowdowns](results/recheck-all-e8327cc-60.csv)
against 036f363 retained higher repeat medians, adding 0.055 s in total.

Relative to 34a00a5, Problem05_label49+token_ring returned to 32.94 s from
a timeout. It can finish before the clock search. Of the [12 previously
relaxed cases](results/projection-clock-recheck-e8327cc-60.csv), five now
kept all constraints. Those five took 58.08 and 44.30 s in the full runs.
Across all 12, the sums of fixed-core medians were 151.21 and 134.39 s.
Much of the difference came from the unchanged p151. p129, p472 and p567
improved in all three pairs. p585 regressed in all three, from 9.91 to
14.90 s by median, with 520 clauses instead of 399. See also the [two
clock controls](results/unchanged-clock-recheck-e8327cc-60.csv), [Sokoban
repeats](results/bridge-recheck-e8327cc-60.csv) and [three comparisons
with 6804646](results/peak-recheck-e8327cc-60.csv).
